module

public import Nilpotent.Ergodic.Transference
public import Nilpotent.Geometry.CellBoundary
public import Nilpotent.Incidence.RowResidues

/-!
# Vertical coordinates
-/

@[expose] public section

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Free integral coordinates on the kernel of the horizontal projection. -/
def verticalLatticeCoordinates : (M.verticalIndices → ℤ) ≃ M.Vertical (R := ℤ) where
  toFun a := ⟨⟨fun i => if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then a ⟨i,h⟩ else 0⟩, by
    change ofAdd ((if h : M.xIndex ≠ M.xIndex ∧ M.xIndex ≠ M.yIndex then a ⟨M.xIndex,h⟩ else 0),
      (if h : M.yIndex ≠ M.xIndex ∧ M.yIndex ≠ M.yIndex then a ⟨M.yIndex,h⟩ else 0)) = 1
    simp⟩
  invFun u i := u.val.coord i.val
  left_inv a := by
    funext i
    exact dite_eq_left i.property
  right_inv u := by
    apply Subtype.ext
    ext i
    have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg toAdd u.property
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · exact dite_eq_left hi
    · simp only [not_and_or,not_not] at hi
      rcases hi with rfl | rfl
      · simpa using (congrArg Prod.fst hu).symm
      · simpa using (congrArg Prod.snd hu).symm

/-- Integer representatives whose dilation by `1/s` lies in the vertical cube. -/
def verticalGridBox (s : ℕ) : Finset (M.Vertical (R := ℤ)) :=
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  (Fintype.piFinset (fun i : M.verticalIndices =>
    Finset.Ico (0 : ℤ) ((s : ℤ)^M.weight i.val))).map M.verticalLatticeCoordinates.toEmbedding

theorem verticalGridBox_card (s : ℕ) : (M.verticalGridBox s).card = s^M.verticalDimension := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  have h (i : M.verticalIndices) : (Finset.Ico (0 : ℤ) ((s : ℤ)^M.weight i.val)).card =
      s^M.weight i.val := by
    rw [Int.card_Ico,sub_zero,← Nat.cast_pow,Int.toNat_natCast]
  simp only [verticalGridBox,card_map,Fintype.card_piFinset,h,prod_pow_eq_pow_sum,
    M.sum_weight_verticalIndices,verticalDimension]

theorem mem_verticalGridBox {s : ℕ} (hs : 0 < s) (u : M.Vertical (R := ℤ)) :
    u ∈ M.verticalGridBox s ↔ ∀ i, 0 ≤ u.val.coord i ∧ u.val.coord i < (s : ℤ)^M.weight i := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  rw [verticalGridBox,mem_map_equiv,Fintype.mem_piFinset]
  simp only [mem_Ico]
  constructor
  · intro h i
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · exact h ⟨i,hi⟩
    · have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg toAdd u.property
      have hz : u.val.coord i = 0 := by
        simp only [not_and_or,not_not] at hi
        rcases hi with rfl | rfl
        · exact congrArg Prod.fst hu
        · exact congrArg Prod.snd hu
      rw [hz]
      exact ⟨le_rfl,by positivity⟩
  · intro h i
    exact h i.val

def verticalLatticeDilate (s : ℕ) (m : M.Vertical (R := ℤ)) : M.Vertical (R := ℤ) :=
  ⟨M.dilate (s : ℤ) m.val,by
    have h : (m.val.coord M.xIndex,m.val.coord M.yIndex) = (0,0) := congrArg toAdd m.property
    change ofAdd ((s : ℤ)^M.weight M.xIndex*m.val.coord M.xIndex,
      (s : ℤ)^M.weight M.yIndex*m.val.coord M.yIndex) = 1
    rw [show m.val.coord M.xIndex = 0 from congrArg Prod.fst h,
      show m.val.coord M.yIndex = 0 from congrArg Prod.snd h,mul_zero,mul_zero]
    rfl⟩

def scaledVerticalGrid (s : ℕ) (u : M.Vertical (R := ℤ)) : M.Vertical (R := ℝ) :=
  M.verticalDilation (s : ℝ)⁻¹ (M.verticalCoefficientHom (Int.castRingHom ℝ) u)

theorem mem_verticalGridBox_iff_cube {s : ℕ} (hs : 0 < s) (u : M.Vertical (R := ℤ)) :
    u ∈ M.verticalGridBox s ↔
      ∀ i, (M.scaledVerticalGrid s u).val.coord i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [M.mem_verticalGridBox hs]
  apply forall_congr'
  intro i
  change _ ↔ ((s : ℝ)⁻¹)^M.weight i * (u.val.coord i : ℝ) ∈ Set.Ico (0 : ℝ) 1
  have hp : 0 < (s : ℝ)^M.weight i := by positivity
  rw [Set.mem_Ico,inv_pow,← div_eq_inv_mul,le_div_iff₀ hp,div_lt_iff₀ hp,zero_mul,one_mul]
  norm_cast

/-- Multiplication on the right by `m⁻¹` preserves the grid of mesh `1/s`. -/
theorem scaledVerticalGrid_translate {s : ℕ} (hs : 0 < s) (u m : M.Vertical (R := ℤ)) :
    (M.scaledVerticalGrid s (u * (M.verticalLatticeDilate s m)⁻¹)).val =
      (M.scaledVerticalGrid s u).val * (M.latticeReal m.val)⁻¹ := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have hinv (p : M.Point ℤ) : M.latticeReal p⁻¹ = (M.latticeReal p)⁻¹ :=
    map_inv (M.coefficientHom (Int.castRingHom ℝ)) p
  have hdinv (p : M.Point ℝ) : M.dilate (s : ℝ)⁻¹ p⁻¹ = (M.dilate (s : ℝ)⁻¹ p)⁻¹ :=
    map_inv (M.dilationHom (s : ℝ)⁻¹) p
  change M.dilate (s : ℝ)⁻¹ (M.latticeReal (u.val*(M.dilate (s : ℤ) m.val)⁻¹)) = _
  rw [M.latticeReal_mul,hinv,M.latticeReal_dilate,Int.cast_natCast,M.dilate_mul_point,hdinv,
    M.dilate_comp,inv_mul_cancel₀ hs',M.dilate_one]
  rfl

def translatedVerticalGridBox (s : ℕ) (m : M.Vertical (R := ℤ)) : Finset (M.Vertical (R := ℤ)) :=
  (M.verticalGridBox s).map (Equiv.mulRight (M.verticalLatticeDilate s m)).toEmbedding

theorem translatedVerticalGridBox_card (s : ℕ) (m : M.Vertical (R := ℤ)) :
    (M.translatedVerticalGridBox s m).card = s^M.verticalDimension := by
  rw [translatedVerticalGridBox,card_map,M.verticalGridBox_card]

theorem translatedVerticalGridBox_mass {s : ℕ} (hs : 0 < s) (m : M.Vertical (R := ℤ)) :
    ∑ _u ∈ M.translatedVerticalGridBox s m, ((s : ℝ)^M.verticalDimension)⁻¹ = 1 := by
  rw [sum_const,nsmul_eq_mul,M.translatedVerticalGridBox_card,Nat.cast_pow,mul_inv_cancel₀]
  positivity

theorem mem_translatedVerticalGridBox (s : ℕ) (u m : M.Vertical (R := ℤ)) :
    u ∈ M.translatedVerticalGridBox s m ↔ u*(M.verticalLatticeDilate s m)⁻¹ ∈ M.verticalGridBox s := by
  rw [translatedVerticalGridBox,mem_map_equiv]
  rfl

theorem mem_translatedVerticalGridBox_iff {s : ℕ} (hs : 0 < s) (u m : M.Vertical (R := ℤ)) :
    u ∈ M.translatedVerticalGridBox s m ↔
      ∃ ρ : M.Vertical (R := ℝ), (∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) ∧
        ρ.val*M.latticeReal m.val = (M.scaledVerticalGrid s u).val := by
  rw [M.mem_translatedVerticalGridBox,M.mem_verticalGridBox_iff_cube hs]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [M.scaledVerticalGrid_translate hs,inv_mul_cancel_right]
  · rintro ⟨ρ,hρ,he⟩ i
    rw [M.scaledVerticalGrid_translate hs,← he,mul_inv_cancel_right]
    exact hρ i

theorem verticalGridBox_partition {s : ℕ} (hs : 0 < s) (u : M.Vertical (R := ℤ)) :
    ∃! m, u ∈ M.translatedVerticalGridBox s m := by
  simp_rw [M.mem_translatedVerticalGridBox_iff hs]
  exact M.cubeVerticalDivision (M.scaledVerticalGrid s u)

end NilpotentActions.GradedModel
end
