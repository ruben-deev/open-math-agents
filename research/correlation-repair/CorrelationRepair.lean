import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Core lemmas for the narrow-band correlation repair reduction.
These lemmas do not assert NP-hardness or the existence of the auxiliary frame system.
-/
namespace CorrelationRepair
open scoped InnerProductSpace

/-- An edge edit touches at most two frames. For edits with fewer than two
frame endpoints, arbitrary labels can be supplied for the unused endpoints. -/
theorem cleanFrame {Edit Frame : Type*} [Fintype Frame] [DecidableEq Frame]
    (edits : Finset Edit) (left right : Edit → Frame)
    (budget : 2 * edits.card < Fintype.card Frame) :
    ∃ f : Frame, ∀ e ∈ edits, left e ≠ f ∧ right e ≠ f := by
  classical
  by_contra! h
  have covers : (Finset.univ : Finset Frame) ⊆ edits.image left ∪ edits.image right := by
    intro f _
    obtain ⟨e, he, bad⟩ := h f
    by_cases hl : left e = f
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, bad hl⟩)
  have hc := Finset.card_le_card covers
  rw [Finset.card_univ] at hc
  have hu := Finset.card_union_le (edits.image left) (edits.image right)
  have hl : (edits.image left).card ≤ edits.card := Finset.card_image_le
  have hr : (edits.image right).card ≤ edits.card := Finset.card_image_le
  omega

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the responses to every anchor agree, they agree throughout the anchor span. -/
theorem agreementOnSpan (anchors : Set E) (x h : E)
    (agree : ∀ w ∈ anchors, inner ℝ x w = inner ℝ h w)
    {w : E} (hw : w ∈ Submodule.span ℝ anchors) :
    inner ℝ x w = inner ℝ h w := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact agree w hw
  | zero => simp
  | add v w _ _ hv hw => simp [inner_add_right, hv, hw]
  | smul a v _ hv => simp [real_inner_smul_right, hv]

/-- Decode the unit Gram vectors from the unedited frame. Their off-diagonal
entries preserve an original measurement exactly when its encoded pair was preserved. -/
theorem decode (anchors : Set E) (v h : I → E) (A : I → I → ℝ)
    (hspan : ∀ i, h i ∈ Submodule.span ℝ anchors)
    (agree : ∀ i w, w ∈ anchors → inner ℝ (v i) w = inner ℝ (h i) w)
    (unit : ∀ i, inner ℝ (v i) (v i) = 1)
    (diag : ∀ i, inner ℝ (h i) (h i) = 99 / 100)
    (off : ∀ i j, i ≠ j → inner ℝ (h i) (h j) = 1 / 2) :
    ∃ u : I → E, (∀ i, inner ℝ (u i) (u i) = 1) ∧
      ∀ i j, i ≠ j →
        (inner ℝ (u i) (u j) = A i j ↔
         inner ℝ (v i) (v j) = 1 / 2 + A i j / 100) := by
  have vh (i j : I) : inner ℝ (v i) (h j) = inner ℝ (h i) (h j) :=
    agreementOnSpan anchors (v i) (h i) (agree i) (hspan j)
  have hv (i j : I) : inner ℝ (h i) (v j) = inner ℝ (h i) (h j) := by
    rw [real_inner_comm (v j) (h i), vh, real_inner_comm (h i) (h j)]
  refine ⟨fun i => (10 : ℝ) • (v i - h i), ?_, ?_⟩
  · intro i
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, vh, hv, unit, diag]
    norm_num
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, vh, hv, off i j hij]
    constructor <;> intro heq <;> linarith

/-- Realizing a candidate repair in an orthogonal residual space preserves
exactly its changed primary pairs. The auxiliary anchors are orthogonal to
all residual vectors, so their inner products are preserved as well. -/
theorem encode (anchors : Set E) (h u : I → E) (A : I → I → ℝ)
    (diag : ∀ i, inner ℝ (h i) (h i) = 99 / 100)
    (off : ∀ i j, i ≠ j → inner ℝ (h i) (h j) = 1 / 2)
    (unit : ∀ i, inner ℝ (u i) (u i) = 1)
    (orth : ∀ i j, inner ℝ (h i) (u j) = 0)
    (aux : ∀ i w, w ∈ anchors → inner ℝ (u i) w = 0) :
    ∃ v : I → E, (∀ i, inner ℝ (v i) (v i) = 1) ∧
      (∀ i w, w ∈ anchors → inner ℝ (v i) w = inner ℝ (h i) w) ∧
      ∀ i j, i ≠ j →
        (inner ℝ (v i) (v j) = 1 / 2 + A i j / 100 ↔
         inner ℝ (u i) (u j) = A i j) := by
  have rev (i j : I) : inner ℝ (u i) (h j) = 0 := by
    rw [real_inner_comm (h j) (u i), orth]
  refine ⟨fun i => h i + (1/10 : ℝ) • u i, ?_, ?_, ?_⟩
  · intro i
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, orth, rev, diag, unit]
    norm_num
  · intro i w hw
    simp [inner_add_left, real_inner_smul_left, aux i w hw]
  · intro i j hij
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, orth, rev, off i j hij]
    constructor <;> intro heq <;> linarith

end CorrelationRepair
#print axioms CorrelationRepair.cleanFrame
#print axioms CorrelationRepair.decode

#print axioms CorrelationRepair.encode
