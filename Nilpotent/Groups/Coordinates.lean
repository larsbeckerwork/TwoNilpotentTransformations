module

public import Nilpotent.Statements

/-!
# Coordinates
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions

universe u

/-- The multiplication table in homogeneous exponential coordinates.
    The identities here are algebraic obligations for a concrete model. -/
structure GradedModel (d : ℕ) where
  Index : Type u
  finiteIndex : Fintype Index
  weight : Index → ℕ
  positive : ∀ i, 0 < weight i
  bound : ∀ i, weight i ≤ d
  xIndex : Index
  yIndex : Index
  distinct : xIndex ≠ yIndex
  xWeight : weight xIndex = 1
  yWeight : weight yIndex = 1
  horizontal : ∀ i, weight i = 1 → i = xIndex ∨ i = yIndex
  correction : Index → MvPolynomial (Index ⊕ Index) ℤ
  mixed : ∀ i m, (correction i).coeff m ≠ 0 →
    (∃ j, m (Sum.inl j) ≠ 0) ∧ (∃ j, m (Sum.inr j) ≠ 0)
  homogeneous : ∀ i m, (correction i).coeff m ≠ 0 →
    m.sum (fun j k => (Sum.elim weight weight j) * k) = weight i

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{u} d)

def homogeneousDimension : ℕ :=
  let : Fintype M.Index := M.finiteIndex
  ∑ i : M.Index, M.weight i

abbrev rowDimension := M.homogeneousDimension - 1
abbrev verticalDimension := M.homogeneousDimension - 2

theorem correction_support_weight_lt {i : M.Index} {m : (M.Index ⊕ M.Index) →₀ ℕ}
    (hm : (M.correction i).coeff m ≠ 0) {j : M.Index ⊕ M.Index} (hj : m j ≠ 0) :
    Sum.elim M.weight M.weight j < M.weight i := by
  classical
  let w := Sum.elim M.weight M.weight
  have hw (j : M.Index ⊕ M.Index) : 0 < w j := by cases j <;> exact M.positive _
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := M.mixed i m hm
  have hex : ∃ k, k ≠ j ∧ m k ≠ 0 := by
    cases j with
    | inl j => exact ⟨Sum.inr b, by simp, hb⟩
    | inr j => exact ⟨Sum.inl a, by simp, ha⟩
  obtain ⟨k, hkj, hk⟩ := hex
  have hsub : ({j,k} : Finset (M.Index ⊕ M.Index)) ⊆ m.support := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Finsupp.mem_support_iff.mpr hj
    · obtain rfl := mem_singleton.mp hz
      exact Finsupp.mem_support_iff.mpr hk
  have hsum : (∑ z ∈ m.support, w z*m z) = M.weight i := M.homogeneous i m hm
  have hh := sum_le_sum_of_subset_of_nonneg hsub (f := fun z => w z*m z) (fun _ _ _ => Nat.zero_le _)
  have hstep : w j ≤ w j*m j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj)
  have hstep' : 0 < w k*m k := Nat.mul_pos (hw k) (Nat.pos_of_ne_zero hk)
  simp only [sum_insert, mem_singleton, hkj.symm, not_false_eq_true, sum_singleton, hsum] at hh
  change w j < M.weight i
  omega

theorem correction_eval_congr_below {R : Type*} [CommRing R] (i : M.Index)
    {x y : M.Index ⊕ M.Index → R}
    (h : ∀ j, Sum.elim M.weight M.weight j < M.weight i → x j = y j) :
    (M.correction i).eval₂ (Int.castRingHom R) x = (M.correction i).eval₂ (Int.castRingHom R) y := by
  classical
  simp only [MvPolynomial.eval₂_eq]
  apply sum_congr rfl
  intro m hm
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [h j (M.correction_support_weight_lt (MvPolynomial.mem_support_iff.mp hm) (Finsupp.mem_support_iff.mp hj))]

/-- Group coordinates have their own type so the additive coordinate group is still available. -/
@[ext] structure Point (R : Type*) where
  coord : M.Index → R

def product {R : Type*} [CommRing R] (a b : M.Point R) : M.Point R :=
  ⟨fun i => a.coord i + b.coord i + MvPolynomial.eval₂ (Int.castRingHom R)
    (Sum.elim a.coord b.coord) (M.correction i)⟩

def origin {R : Type*} [Zero R] : M.Point R := ⟨fun _ => 0⟩

def opposite {R : Type*} [Neg R] (a : M.Point R) : M.Point R := ⟨fun i => -a.coord i⟩

open scoped Classical in
def coordinateAxis {R : Type*} [Zero R] (i : M.Index) (x : R) : M.Point R :=
  ⟨fun j => if j = i then x else 0⟩

def coeffMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : M.Point R) : M.Point S := ⟨fun i => φ (a.coord i)⟩

theorem coeffMap_product {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : M.Point R) :
    M.coeffMap φ (M.product a b) = M.product (M.coeffMap φ a) (M.coeffMap φ b) := by
  ext i
  simp only [coeffMap, product, map_add, MvPolynomial.hom_eval₂]
  have hcast : φ.comp (Int.castRingHom R) = Int.castRingHom S := by
    ext k
    simp
  rw [hcast]
  have harg : (fun j => φ (Sum.elim a.coord b.coord j)) =
      Sum.elim (fun i => φ (a.coord i)) (fun i => φ (b.coord i)) := by
    funext j
    cases j <;> rfl
  rw [harg]

theorem coeffMap_origin {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    M.coeffMap φ (M.origin : M.Point R) = M.origin := by
  ext i
  simp [coeffMap, origin]

theorem coeffMap_opposite {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : M.Point R) : M.coeffMap φ (M.opposite a) = M.opposite (M.coeffMap φ a) := by
  ext i
  simp [coeffMap, opposite]

theorem coeffMap_coordinateAxis {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : M.Index) (x : R) : M.coeffMap φ (M.coordinateAxis i x) = M.coordinateAxis i (φ x) := by
  classical
  ext j
  by_cases hj : j = i <;> simp [coeffMap, coordinateAxis, hj]

abbrev PolynomialRing := MvPolynomial (Fin 3 × M.Index) ℤ

def genericPoint (slot : Fin 3) : M.Point M.PolynomialRing :=
  ⟨fun i => MvPolynomial.X (slot, i)⟩

/-- Algebraic certificates for the product, over the ring with three generic points. -/
class ProductLaws : Prop where
  assoc :
    M.product (M.product (M.genericPoint 0) (M.genericPoint 1)) (M.genericPoint 2) =
      M.product (M.genericPoint 0) (M.product (M.genericPoint 1) (M.genericPoint 2))
  leftId : M.product M.origin (M.genericPoint 0) = M.genericPoint 0
  leftInv : M.product (M.opposite (M.genericPoint 0)) (M.genericPoint 0) = M.origin

class AxisLaws : Prop where
  add (i : M.Index) (hi : i = M.xIndex ∨ i = M.yIndex) :
    M.product (M.coordinateAxis i (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ))
      (M.coordinateAxis i (MvPolynomial.X 1)) = M.coordinateAxis i (MvPolynomial.X 0 + MvPolynomial.X 1)

theorem coordinateAxis_add {R : Type*} [CommRing R] [M.AxisLaws] (i : M.Index)
    (hi : i = M.xIndex ∨ i = M.yIndex) (s t : R) :
    M.product (M.coordinateAxis i s) (M.coordinateAxis i t) = M.coordinateAxis i (s+t) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (![s,t] : Fin 2 → R)
  have h := congrArg (M.coeffMap φ) (AxisLaws.add (M := M) i hi)
  simpa [φ, M.coeffMap_product, M.coeffMap_coordinateAxis] using h

def specialize {R : Type*} [CommRing R] (p : Fin 3 → M.Point R) :
    M.PolynomialRing →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => (p i.1).coord i.2)

theorem specialize_genericPoint {R : Type*} [CommRing R] (p : Fin 3 → M.Point R)
    (k : Fin 3) : M.coeffMap (M.specialize p) (M.genericPoint k) = p k := by
  ext i
  simp [coeffMap, specialize, genericPoint]

instance {R : Type*} [CommRing R] [M.ProductLaws] : Group (M.Point R) := by
  letI : Mul (M.Point R) := ⟨M.product⟩
  letI : One (M.Point R) := ⟨M.origin⟩
  letI : Inv (M.Point R) := ⟨M.opposite⟩
  apply Group.ofLeftAxioms
  · intro a b c
    let p : Fin 3 → M.Point R := ![a,b,c]
    have h := congrArg (M.coeffMap (M.specialize p)) (ProductLaws.assoc (M := M))
    change M.product (M.product a b) c = M.product a (M.product b c)
    simpa [M.coeffMap_product, M.specialize_genericPoint, p] using h
  · intro a
    change M.product M.origin a = a
    have h := congrArg (M.coeffMap (M.specialize fun _ => a)) (ProductLaws.leftId (M := M))
    simpa only [M.coeffMap_product, M.coeffMap_origin, M.specialize_genericPoint] using h
  · intro a
    change M.product (M.opposite a) a = M.origin
    have h := congrArg (M.coeffMap (M.specialize fun _ => a)) (ProductLaws.leftInv (M := M))
    simpa only [M.coeffMap_product, M.coeffMap_origin, M.coeffMap_opposite,
      M.specialize_genericPoint] using h

def coefficientHom {R S : Type*} [CommRing R] [CommRing S] [M.ProductLaws]
    (φ : R →+* S) : M.Point R →* M.Point S where
  toFun := M.coeffMap φ
  map_one' := M.coeffMap_origin φ
  map_mul' := M.coeffMap_product φ

inductive BracketTree where
  | x
  | y
  | bracket (left right : BracketTree)

namespace BracketTree

def leaves : BracketTree → ℕ
  | .x | .y => 1
  | .bracket left right => left.leaves + right.leaves

def evaluate {P T : Type*} [Group P] (X Y : T → P) :
    (tree : BracketTree) → (Fin tree.leaves → T) → P
  | .x, t => X (t ⟨0, Nat.zero_lt_one⟩)
  | .y, t => Y (t ⟨0, Nat.zero_lt_one⟩)
  | .bracket left right, t =>
    let a := left.evaluate X Y (t ∘ Fin.castAdd right.leaves)
    let b := right.evaluate X Y (t ∘ Fin.natAdd left.leaves)
    a * b * a⁻¹ * b⁻¹

end BracketTree

def bracketValue {R : Type*} [CommRing R] [M.ProductLaws] (tree : BracketTree)
    (t : Fin tree.leaves → R) : M.Point R :=
  tree.evaluate (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex) t

open scoped Classical in
/-- Brackets in the two axes witness every coordinate on the associated graded group. -/
class BracketLaws [M.ProductLaws] : Prop where
  witness (i : M.Index) : ∃ (tree : BracketTree) (m : ℤ),
    tree.leaves = M.weight i ∧ m ≠ 0 ∧
    ∀ j, M.weight j ≤ M.weight i →
      (M.bracketValue tree (MvPolynomial.X : Fin tree.leaves → MvPolynomial (Fin tree.leaves) ℤ)).coord j =
        if j = i then MvPolynomial.C m * ∏ k : Fin tree.leaves, MvPolynomial.X k else 0

theorem map_bracketValue {R S : Type*} [CommRing R] [CommRing S] [M.ProductLaws]
    (φ : R →+* S) (tree : BracketTree) (t : Fin tree.leaves → R) :
    M.coefficientHom φ (M.bracketValue tree t) = M.bracketValue tree (φ ∘ t) := by
  induction tree with
  | x => exact M.coeffMap_coordinateAxis φ _ _
  | y => exact M.coeffMap_coordinateAxis φ _ _
  | bracket a b iha ihb =>
    simp only [bracketValue, BracketTree.evaluate, map_mul, map_inv]
    rw [show (M.coefficientHom φ) (a.evaluate (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
      (t ∘ Fin.castAdd b.leaves)) =
        M.bracketValue a (φ ∘ (t ∘ Fin.castAdd b.leaves)) from iha _,
      show (M.coefficientHom φ) (b.evaluate (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
      (t ∘ Fin.natAdd a.leaves)) =
        M.bracketValue b (φ ∘ (t ∘ Fin.natAdd a.leaves)) from ihb _]
    rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) {R : Type*} [CommRing R]

def dilate (r : R) (a : M.Point R) : M.Point R :=
  ⟨fun i => r ^ M.weight i * a.coord i⟩

theorem dilate_one (a : M.Point R) : M.dilate 1 a = a := by
  ext i
  simp [dilate]

theorem dilate_comp (r s : R) (a : M.Point R) :
    M.dilate r (M.dilate s a) = M.dilate (r*s) a := by
  ext i
  simp only [dilate, mul_pow, mul_assoc]

theorem dilate_coordinateAxis (r s : R) (i : M.Index) (hi : M.weight i = 1) :
    M.dilate r (M.coordinateAxis i s) = M.coordinateAxis i (r*s) := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp [dilate, coordinateAxis, hi]
  · simp [dilate, coordinateAxis, h]

theorem coeffMap_dilate {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (a : M.Point R) :
    M.coeffMap φ (M.dilate r a) = M.dilate (φ r) (M.coeffMap φ a) := by
  ext i
  simp [dilate, coeffMap]

theorem eval_dilate (r : R) (i : M.Index) (z : M.Index ⊕ M.Index → R) :
    (M.correction i).eval₂ (Int.castRingHom R)
      (fun j => r ^ Sum.elim M.weight M.weight j * z j) =
      r ^ M.weight i * (M.correction i).eval₂ (Int.castRingHom R) z := by
  simp only [MvPolynomial.eval₂_eq, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hc := MvPolynomial.mem_support_iff.mp hm
  have hw := M.homogeneous i m hc
  change (∑ j ∈ m.support, Sum.elim M.weight M.weight j * m j) = M.weight i at hw
  simp only [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, hw]
  ring

theorem dilate_product (r : R) (a b : M.Point R) :
    M.dilate r (M.product a b) = M.product (M.dilate r a) (M.dilate r b) := by
  ext i
  simp only [dilate, product]
  have h :
      Sum.elim (fun i => r ^ M.weight i * a.coord i)
        (fun i => r ^ M.weight i * b.coord i) =
        fun j => r ^ Sum.elim M.weight M.weight j * Sum.elim a.coord b.coord j := by
    funext j
    cases j <;> rfl
  rw [h, M.eval_dilate]
  ring

def dilationHom [M.ProductLaws] (r : R) : M.Point R →* M.Point R where
  toFun := M.dilate r
  map_one' := by
    change M.dilate r M.origin = M.origin
    ext i
    simp [dilate, origin]
  map_mul' := M.dilate_product r

def dilationEquiv [M.ProductLaws] (r : ℝ) (hr : r ≠ 0) : M.Point ℝ ≃* M.Point ℝ where
  toFun := M.dilate r
  invFun := M.dilate r⁻¹
  left_inv a := by rw [M.dilate_comp, inv_mul_cancel₀ hr, M.dilate_one]
  right_inv a := by rw [M.dilate_comp, mul_inv_cancel₀ hr, M.dilate_one]
  map_mul' := M.dilate_product r

/-- Integral coordinates reduce to a group point modulo any natural modulus. -/
def reduceMod [M.ProductLaws] (n : ℕ) : M.Point ℤ →* M.Point (ZMod n) :=
  M.coefficientHom (Int.castRingHom (ZMod n))

theorem reduceMod_dilate [M.ProductLaws] (n : ℕ) (r : ℤ) (a : M.Point ℤ) :
    M.reduceMod n (M.dilate r a) = M.dilate (r : ZMod n) (M.reduceMod n a) :=
  M.coeffMap_dilate (Int.castRingHom (ZMod n)) r a

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open Multiplicative
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem correction_eq_zero_at_weight_one (i : M.Index) (hi : M.weight i = 1) :
    M.correction i = 0 := by
  classical
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hc
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := M.mixed i m hc
  have hw := M.homogeneous i m hc
  rw [hi] at hw
  change (∑ j ∈ m.support, Sum.elim M.weight M.weight j * m j) = 1 at hw
  have hsub : ({Sum.inl u, Sum.inr v} : Finset (M.Index ⊕ M.Index)) ⊆ m.support := by
    simp [Finset.insert_subset_iff, Finsupp.mem_support_iff, hu, hv]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun j => Sum.elim M.weight M.weight j * m j) (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_insert, Finset.mem_singleton, Sum.inl_ne_inr, not_false_eq_true,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, hw] at hle
  have h0 : 0 < M.weight u * m (Sum.inl u) := Nat.mul_pos (M.positive u) (Nat.pos_of_ne_zero hu)
  have h1 : 0 < M.weight v * m (Sum.inr v) := Nat.mul_pos (M.positive v) (Nat.pos_of_ne_zero hv)
  omega

variable [M.ProductLaws] {R : Type*} [CommRing R]

/-- Reading the two coordinates of weight one gives a homomorphism to the additive plane. -/
def horizontalHom : M.Point R →* Multiplicative (R × R) where
  toFun a := Multiplicative.ofAdd (a.coord M.xIndex, a.coord M.yIndex)
  map_one' := rfl
  map_mul' a b := by
    change Multiplicative.ofAdd ((M.product a b).coord M.xIndex,
      (M.product a b).coord M.yIndex) = Multiplicative.ofAdd
        (a.coord M.xIndex + b.coord M.xIndex, a.coord M.yIndex + b.coord M.yIndex)
    simp only [product]
    rw [M.correction_eq_zero_at_weight_one M.xIndex M.xWeight,
      M.correction_eq_zero_at_weight_one M.yIndex M.yWeight]
    simp

abbrev Vertical := (M.horizontalHom (R := R)).ker

abbrev xAxis (x : R) : M.Point R := M.coordinateAxis M.xIndex x
abbrev yAxis (y : R) : M.Point R := M.coordinateAxis M.yIndex y

@[simp] theorem horizontalHom_xAxis (x : R) :
    M.horizontalHom (M.xAxis x) = Multiplicative.ofAdd (x, 0) := by
  change Multiplicative.ofAdd
    ((M.coordinateAxis M.xIndex x).coord M.xIndex, (M.coordinateAxis M.xIndex x).coord M.yIndex) = _
  simp [coordinateAxis, M.distinct.symm]

@[simp] theorem horizontalHom_yAxis (y : R) :
    M.horizontalHom (M.yAxis y) = Multiplicative.ofAdd (0, y) := by
  change Multiplicative.ofAdd
    ((M.coordinateAxis M.yIndex y).coord M.xIndex, (M.coordinateAxis M.yIndex y).coord M.yIndex) = _
  simp [coordinateAxis, M.distinct]

def sectionYX (p : R × R) : M.Point R := M.yAxis p.2 * M.xAxis p.1
def sectionXY (p : R × R) : M.Point R := M.xAxis p.1 * M.yAxis p.2

theorem horizontalHom_sectionYX (p : R × R) :
    M.horizontalHom (M.sectionYX p) = Multiplicative.ofAdd p := by
  rw [sectionYX, map_mul, horizontalHom_xAxis, horizontalHom_yAxis, ← ofAdd_add]
  simp

theorem horizontalHom_sectionXY (p : R × R) :
    M.horizontalHom (M.sectionXY p) = Multiplicative.ofAdd p := by
  rw [sectionXY, map_mul, horizontalHom_xAxis, horizontalHom_yAxis, ← ofAdd_add]
  simp

/-- Use a section of the horizontal projection to write a point as a section value
    followed by a vertical factor. -/
def rowWithSection (s : R × R → M.Point R)
    (hs : ∀ p, M.horizontalHom (s p) = Multiplicative.ofAdd p) :
    ((R × R) × M.Vertical (R := R)) ≃ M.Point R where
  toFun p := s p.1 * (p.2 : M.Point R)
  invFun g :=
    let p := (M.horizontalHom g).toAdd
    (p, ⟨(s p)⁻¹ * g, by
      change M.horizontalHom ((s p)⁻¹ * g) = 1
      rw [map_mul, map_inv, hs, ofAdd_toAdd, inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨p, u⟩
    have h : (M.horizontalHom (s p * (u : M.Point R))).toAdd = p := by
      have hu : M.horizontalHom (u : M.Point R) = 1 := u.property
      rw [map_mul, hs, hu, mul_one]
      rfl
    apply Prod.ext h
    apply Subtype.ext
    change (s ((M.horizontalHom (s p * (u : M.Point R))).toAdd))⁻¹ *
      (s p * (u : M.Point R)) = (u : M.Point R)
    rw [h, inv_mul_cancel_left]
  right_inv := by
    intro g
    change s (M.horizontalHom g).toAdd * ((s (M.horizontalHom g).toAdd)⁻¹ * g) = g
    rw [mul_inv_cancel_left]

def rowYX : ((R × R) × M.Vertical (R := R)) ≃ M.Point R :=
  M.rowWithSection M.sectionYX M.horizontalHom_sectionYX

def rowXY : ((R × R) × M.Vertical (R := R)) ≃ M.Point R :=
  M.rowWithSection M.sectionXY M.horizontalHom_sectionXY

theorem row_switch (p : R × R) (u : M.Vertical (R := R)) :
    (M.rowXY.symm (M.rowYX (p,u))).2.val =
      (M.xAxis p.1 * M.yAxis p.2)⁻¹ * (M.yAxis p.2 * M.xAxis p.1) * (u : M.Point R) := by
  have hu : M.horizontalHom (u : M.Point R) = 1 := u.property
  change (M.sectionXY ((M.horizontalHom (M.sectionYX p * (u : M.Point R))).toAdd))⁻¹ *
      (M.sectionYX p * (u : M.Point R)) = (M.sectionXY p)⁻¹ * M.sectionYX p * (u : M.Point R)
  rw [map_mul, M.horizontalHom_sectionYX, hu, mul_one, mul_assoc]
  rfl

def rowSwitchFactor (p : R × R) : M.Vertical (R := R) :=
  (M.rowXY.symm (M.rowYX (p,1))).2

theorem rowSwitchFactor_val (p : R × R) :
    (M.rowSwitchFactor p).val = (M.xAxis p.1 * M.yAxis p.2)⁻¹ * (M.yAxis p.2 * M.xAxis p.1) := by
  simpa only [rowSwitchFactor, Subgroup.coe_one, mul_one] using M.row_switch p (1 : M.Vertical (R := R))

/-- Comparing the two row orders acts by a permutation of the vertical lattice. -/
def verticalShift (p : R × R) : M.Vertical (R := R) ≃ M.Vertical (R := R) :=
  Equiv.mulLeft (M.rowSwitchFactor p)

theorem row_switch_eq_verticalShift (p : R × R) (u : M.Vertical (R := R)) :
    (M.rowXY.symm (M.rowYX (p,u))).2 = M.verticalShift p u := by
  apply Subtype.ext
  rw [M.row_switch, verticalShift]
  change _ = (M.rowSwitchFactor p).val * u.val
  rw [M.rowSwitchFactor_val]

theorem xAxis_add [M.AxisLaws] (x y : R) : M.xAxis (x+y) = M.xAxis x * M.xAxis y :=
  (M.coordinateAxis_add M.xIndex (Or.inl rfl) x y).symm

theorem yAxis_add [M.AxisLaws] (x y : R) : M.yAxis (x+y) = M.yAxis x * M.yAxis y :=
  (M.coordinateAxis_add M.yIndex (Or.inr rfl) x y).symm

/-- Reduction on vertical coordinates is the restriction of coefficientwise reduction. -/
def verticalCoefficientHom {S : Type*} [CommRing S] (φ : R →+* S) :
    M.Vertical (R := R) →* M.Vertical (R := S) where
  toFun u := ⟨M.coeffMap φ u.val, by
    have hu : (u.val.coord M.xIndex, u.val.coord M.yIndex) = (0,0) := by
      exact congrArg Multiplicative.toAdd u.property
    change Multiplicative.ofAdd (φ (u.val.coord M.xIndex), φ (u.val.coord M.yIndex)) = 1
    rw [Prod.mk.injEq] at hu
    exact congrArg Multiplicative.ofAdd
      (Prod.ext ((congrArg φ hu.1).trans (map_zero φ)) ((congrArg φ hu.2).trans (map_zero φ)))⟩
  map_one' := Subtype.ext (M.coeffMap_origin φ)
  map_mul' a b := Subtype.ext (M.coeffMap_product φ a.val b.val)

def integerPointBox (D : ℕ) : Finset (M.Point ℤ) := by
  classical
  let : Fintype M.Index := M.finiteIndex
  exact (Fintype.piFinset (fun i : M.Index =>
    Icc (-((D : ℤ) ^ M.weight i)) ((D : ℤ) ^ M.weight i))).map
    ⟨Point.mk, fun _ _ h => congrArg Point.coord h⟩

omit [M.ProductLaws] in
theorem mem_integerPointBox (D : ℕ) (a : M.Point ℤ) :
    a ∈ M.integerPointBox D ↔ ∀ i, |a.coord i| ≤ (D : ℤ)^M.weight i := by
  classical
  let : Fintype M.Index := M.finiteIndex
  constructor
  · intro ha i
    obtain ⟨p, hp, he⟩ := mem_map.mp ha
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    have hc : p i = a.coord i := congrArg (fun p : M.Point ℤ => p.coord i) he
    exact abs_le.mpr (by rw [← hc]; exact hi)
  · intro ha
    apply mem_map.mpr
    exact ⟨a.coord, Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (abs_le.mp (ha i))), by cases a; rfl⟩

def integerVerticalBox (D : ℕ) : Finset (M.Vertical (R := ℤ)) := by
  classical
  exact (M.integerPointBox D).subtype fun a => a ∈ (M.Vertical (R := ℤ))

theorem mem_integerVerticalBox (D : ℕ) (a : M.Vertical (R := ℤ)) :
    a ∈ M.integerVerticalBox D ↔ ∀ i, |a.val.coord i| ≤ (D : ℤ)^M.weight i := by
  classical
  rw [integerVerticalBox, mem_subtype, M.mem_integerPointBox]

def geometry : Geometry (M.Vertical (R := ℤ)) where
  d := d
  q := M.homogeneousDimension
  vertical := M.integerVerticalBox
  shift x y := M.verticalShift (x,y)

end NilpotentActions.GradedModel
end
