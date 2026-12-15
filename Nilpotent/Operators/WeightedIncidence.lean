module

public import Nilpotent.Arithmetic.FourierTails
public import Nilpotent.Geometry.CellBoundary
public import Nilpotent.Operators.Incidence

/-!
# Weighted incidence
-/

@[expose] public section

noncomputable section
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem incidenceRow_pair_injective : Function.Injective (fun g : M.Point ℤ =>
    (M.incidenceRowX g,M.incidenceRowY g)) := by
  intro g h he
  exact M.incidenceRowX_opp_injective (congrArg Prod.fst he)
    (congrArg (fun p : M.IncidenceRow × M.IncidenceRow => p.2.1) he)

theorem leftY_rowYX (a : ℤ) (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.yAxis a*M.rowYX ((x,y),u) = M.rowYX ((x,a+y),u) := by
  change M.yAxis a*((M.yAxis y*M.xAxis x)*u.val) = (M.yAxis (a+y)*M.xAxis x)*u.val
  rw [M.yAxis_add]
  simp only [mul_assoc]

theorem leftX_rowXY (a : ℤ) (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.xAxis a*M.rowXY ((x,y),u) = M.rowXY ((a+x,y),u) := by
  change M.xAxis a*((M.xAxis x*M.yAxis y)*u.val) = (M.xAxis (a+x)*M.yAxis y)*u.val
  rw [M.xAxis_add]
  simp only [mul_assoc]

theorem incidenceRowX_leftY (a : ℤ) (g : M.Point ℤ) : M.incidenceRowX (M.yAxis a*g) = M.incidenceRowX g := by
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := M.rowYX.surjective g
  rw [M.leftY_rowYX]
  change ((M.rowYX.symm (M.rowYX ((x,a+y),u))).1.1,(M.rowYX.symm (M.rowYX ((x,a+y),u))).2) =
    ((M.rowYX.symm (M.rowYX ((x,y),u))).1.1,(M.rowYX.symm (M.rowYX ((x,y),u))).2)
  simp

theorem incidenceRowY_leftX (a : ℤ) (g : M.Point ℤ) : M.incidenceRowY (M.xAxis a*g) = M.incidenceRowY g := by
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := M.rowXY.surjective g
  rw [M.leftX_rowXY]
  change ((M.rowXY.symm (M.rowXY ((a+x,y),u))).1.2,(M.rowXY.symm (M.rowXY ((a+x,y),u))).2) =
    ((M.rowXY.symm (M.rowXY ((x,y),u))).1.2,(M.rowXY.symm (M.rowXY ((x,y),u))).2)
  simp

theorem incidenceRowX_eq_iff_exists_leftY (g h : M.Point ℤ) :
    M.incidenceRowX g = M.incidenceRowX h ↔ ∃ a : ℤ, M.yAxis a*g = h := by
  constructor
  · intro he
    have hx : g.coord M.xIndex = h.coord M.xIndex := congrArg (fun r : M.IncidenceRow => r.1) he
    have hu : (M.rowYX.symm g).2 = (M.rowYX.symm h).2 := congrArg (fun r : M.IncidenceRow => r.2) he
    refine ⟨h.coord M.yIndex-g.coord M.yIndex,?_⟩
    rw [show M.yAxis (h.coord M.yIndex-g.coord M.yIndex)*g =
        M.yAxis (h.coord M.yIndex-g.coord M.yIndex)*M.rowYX (M.rowYX.symm g) by
      rw [M.rowYX.apply_symm_apply]]
    rw [M.leftY_rowYX]
    change M.rowYX ((g.coord M.xIndex,h.coord M.yIndex-g.coord M.yIndex+g.coord M.yIndex),
      (M.rowYX.symm g).2) = h
    rw [sub_add_cancel,hx,hu]
    exact M.rowYX.apply_symm_apply h
  · rintro ⟨a,rfl⟩
    exact (M.incidenceRowX_leftY a g).symm

theorem incidenceRowY_eq_iff_exists_leftX (g h : M.Point ℤ) :
    M.incidenceRowY g = M.incidenceRowY h ↔ ∃ a : ℤ, M.xAxis a*g = h := by
  constructor
  · intro he
    have hy : g.coord M.yIndex = h.coord M.yIndex := congrArg (fun r : M.IncidenceRow => r.1) he
    have hu : (M.rowXY.symm g).2 = (M.rowXY.symm h).2 := congrArg (fun r : M.IncidenceRow => r.2) he
    refine ⟨h.coord M.xIndex-g.coord M.xIndex,?_⟩
    rw [show M.xAxis (h.coord M.xIndex-g.coord M.xIndex)*g =
        M.xAxis (h.coord M.xIndex-g.coord M.xIndex)*M.rowXY (M.rowXY.symm g) by
      rw [M.rowXY.apply_symm_apply]]
    rw [M.leftX_rowXY]
    change M.rowXY ((h.coord M.xIndex-g.coord M.xIndex+g.coord M.xIndex,g.coord M.yIndex),
      (M.rowXY.symm g).2) = h
    rw [sub_add_cancel,hy,hu]
    exact M.rowXY.apply_symm_apply h
  · rintro ⟨a,rfl⟩
    exact (M.incidenceRowY_leftX a g).symm

theorem incidenceRowX_right_mul_congr (p : M.Point ℤ) {g h : M.Point ℤ}
    (he : M.incidenceRowX g = M.incidenceRowX h) : M.incidenceRowX (g*p) = M.incidenceRowX (h*p) := by
  obtain ⟨a,rfl⟩ := (M.incidenceRowX_eq_iff_exists_leftY g h).mp he
  rw [mul_assoc,M.incidenceRowX_leftY]

theorem incidenceRowY_right_mul_congr (p : M.Point ℤ) {g h : M.Point ℤ}
    (he : M.incidenceRowY g = M.incidenceRowY h) : M.incidenceRowY (g*p) = M.incidenceRowY (h*p) := by
  obtain ⟨a,rfl⟩ := (M.incidenceRowY_eq_iff_exists_leftX g h).mp he
  rw [mul_assoc,M.incidenceRowY_leftX]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def transportedRowEquiv {G V : Type*} [Group G] (π : G → V) (σ : V → G)
    (hσ : Function.RightInverse σ π) (hπ : ∀ p : G, ∀ {g h : G}, π g = π h → π (g*p) = π (h*p))
    (p : G) : V ≃ V where
  toFun x := π (σ x*p)
  invFun x := π (σ x*p⁻¹)
  left_inv x := by
    have h := hπ p⁻¹ (hσ (π (σ x*p)))
    rw [mul_inv_cancel_right,hσ] at h
    exact h
  right_inv x := by
    have h := hπ p (hσ (π (σ x*p⁻¹)))
    rw [inv_mul_cancel_right,hσ] at h
    exact h

def incidenceRowX_translate (p : M.Point ℤ) : M.IncidenceRow ≃ M.IncidenceRow :=
  transportedRowEquiv M.incidenceRowX (fun r => M.rowYX ((r.1,0),r.2))
    (fun r => by
      change ((M.rowYX.symm (M.rowYX ((r.1,0),r.2))).1.1,(M.rowYX.symm (M.rowYX ((r.1,0),r.2))).2) = r
      rw [Equiv.symm_apply_apply]) M.incidenceRowX_right_mul_congr p

def incidenceRowY_translate (p : M.Point ℤ) : M.IncidenceRow ≃ M.IncidenceRow :=
  transportedRowEquiv M.incidenceRowY (fun r => M.rowXY ((0,r.1),r.2))
    (fun r => by
      change ((M.rowXY.symm (M.rowXY ((0,r.1),r.2))).1.2,(M.rowXY.symm (M.rowXY ((0,r.1),r.2))).2) = r
      rw [Equiv.symm_apply_apply]) M.incidenceRowY_right_mul_congr p

theorem incidenceRowX_translate_apply (p g : M.Point ℤ) :
    M.incidenceRowX_translate p (M.incidenceRowX g) = M.incidenceRowX (g*p) := by
  change M.incidenceRowX (M.rowYX (((M.incidenceRowX g).1,0),(M.incidenceRowX g).2)*p) = _
  apply M.incidenceRowX_right_mul_congr
  change ((M.rowYX.symm (M.rowYX (((M.incidenceRowX g).1,0),(M.incidenceRowX g).2))).1.1,
    (M.rowYX.symm (M.rowYX (((M.incidenceRowX g).1,0),(M.incidenceRowX g).2))).2) = _
  rw [Equiv.symm_apply_apply]

theorem incidenceRowY_translate_apply (p g : M.Point ℤ) :
    M.incidenceRowY_translate p (M.incidenceRowY g) = M.incidenceRowY (g*p) := by
  change M.incidenceRowY (M.rowXY ((0,(M.incidenceRowY g).1),(M.incidenceRowY g).2)*p) = _
  apply M.incidenceRowY_right_mul_congr
  change ((M.rowXY.symm (M.rowXY ((0,(M.incidenceRowY g).1),(M.incidenceRowY g).2))).1.2,
    (M.rowXY.symm (M.rowXY ((0,(M.incidenceRowY g).1),(M.incidenceRowY g).2))).2) = _
  rw [Equiv.symm_apply_apply]

theorem incidencePointMass_div_rowMass {t : ℝ} (ht : 0 < t) :
    (t^M.homogeneousDimension)⁻¹/(t^M.rowDimension)⁻¹ = t⁻¹ := by
  letI := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [show t^M.homogeneousDimension = t^M.rowDimension*t by
    rw [← pow_succ]; congr 1; exact (Nat.sub_add_cancel hq).symm]
  field_simp

def incidenceEntry (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ) (t : ℝ)
    (x y : M.IncidenceRow) : ℂ :=
  ∑ g ∈ S, if M.incidenceRowX g = x ∧ M.incidenceRowY g = y then J g/(t : ℂ) else 0

theorem incidenceEntry_eq_nonzero_slot (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ) (t : ℝ)
    {g : M.Point ℤ} (hg : g ∈ S) :
    M.incidenceEntry S J t (M.incidenceRowX g) (M.incidenceRowY g) = J g/(t : ℂ) := by
  unfold incidenceEntry
  rw [sum_eq_single g]
  · simp
  · intro h _ hne
    have h' : ¬ (M.incidenceRowX h = M.incidenceRowX g ∧ M.incidenceRowY h = M.incidenceRowY g) := by
      intro he
      exact hne (M.incidenceRow_pair_injective (Prod.ext he.1 he.2))
    simp [h']
  · exact fun h => False.elim (h hg)

theorem incidenceEntry_eq_zero_of_no_edge (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ) (t : ℝ)
    (x y : M.IncidenceRow) (hNo : ¬ ∃ g ∈ S, M.incidenceRowX g = x ∧ M.incidenceRowY g = y) :
    M.incidenceEntry S J t x y = 0 := by
  unfold incidenceEntry
  exact sum_eq_zero fun g hg => if_neg (fun h => hNo ⟨g,hg,h⟩)

theorem incidenceEntry_normalized (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ) {t : ℝ} (ht : 0 < t)
    (x y : M.IncidenceRow) :
    M.incidenceEntry S J t x y =
      ∑ g ∈ S, ((t^M.homogeneousDimension)⁻¹ : ℝ)*J g *
        (if M.incidenceRowX g = x then (Real.sqrt ((t^M.rowDimension)⁻¹) : ℂ)⁻¹ else 0) *
        (if M.incidenceRowY g = y then (Real.sqrt ((t^M.rowDimension)⁻¹) : ℂ)⁻¹ else 0) := by
  unfold incidenceEntry
  apply sum_congr rfl
  intro g _
  by_cases hx : M.incidenceRowX g = x <;> by_cases hy : M.incidenceRowY g = y <;> simp [hx,hy]
  have hSquare : ((Real.sqrt (t^M.rowDimension)) : ℂ)^2 = (t : ℂ)^M.rowDimension := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_pow]
  have hm : (t^M.homogeneousDimension)⁻¹*t^M.rowDimension = t⁻¹ := by
    simpa [div_eq_mul_inv] using M.incidencePointMass_div_rowMass ht
  have he := congrArg (fun x : ℝ => (x : ℂ)) hm
  push_cast at he
  calc
    _ = ((t : ℂ)^M.homogeneousDimension)⁻¹*(t : ℂ)^M.rowDimension*J g := by
      rw [he,div_eq_mul_inv,mul_comm]
    _ = _ := by rw [← hSquare,pow_two]; ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem listSum_flatMap {α M : Type*} [AddMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append, ih]

private theorem listSum_mul (a : ℂ) (l : List ℂ) :
    a*l.sum = (l.map (a*·)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem listSum_norm (l : List ℂ) : ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private theorem listSum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Each triple records two consecutive edges with a common second vertex. -/
def alternatingPaths : ℕ → X → X → List (List (X × Y × X))
  | 0, x, z => if x = z then [[]] else []
  | n+1, x, z => (univ : Finset Y).toList.flatMap fun y =>
      (univ : Finset X).toList.flatMap fun u =>
        (alternatingPaths n u z).map ((x,y,u) :: ·)

def alternatingFactors (J : Matrix X Y ℂ) (p : List (X × Y × X)) : List ℂ :=
  p.flatMap fun e => [J e.1 e.2.1,star (J e.2.2 e.2.1)]

theorem alternatingPaths_length {m : ℕ} {x z : X} {p : List (X × Y × X)}
    (h : p ∈ alternatingPaths (Y := Y) m x z) : p.length = m := by
  induction m generalizing x z p with
  | zero =>
    by_cases he : x = z <;> simp [alternatingPaths,he] at h
    subst p
    rfl
  | succ m ih =>
    simp only [alternatingPaths,List.mem_flatMap,List.mem_map,mem_toList,mem_univ,true_and] at h
    obtain ⟨y,u,q,hq,rfl⟩ := h
    rw [List.length_cons,ih hq]

theorem alternatingFactors_length (J : Matrix X Y ℂ) (p : List (X × Y × X)) :
    (alternatingFactors J p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [alternatingFactors,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at ih ⊢
    omega

theorem gram_pow_entry_paths (J : Matrix X Y ℂ) (m : ℕ) (x z : X) :
    ((J*Jᴴ)^m) x z = ((alternatingPaths (Y := Y) m x z).map fun p => (alternatingFactors J p).prod).sum := by
  induction m generalizing x z with
  | zero => by_cases h : x = z <;> simp [Matrix.one_apply,alternatingPaths,alternatingFactors,h]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp_rw [ih,Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
    simp only [alternatingPaths,List.map_flatMap,listSum_flatMap,List.map_map,
      Function.comp_apply,Finset.sum_map_toList]
    rw [sum_comm]
    apply sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
    rw [listSum_mul,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,alternatingFactors,List.flatMap_cons,
      List.cons_append,List.nil_append,List.prod_cons,mul_assoc]

def alternatingCycles (X Y : Type*) [Fintype X] [Fintype Y] (m : ℕ) : List (List (X × Y × X)) :=
  (univ : Finset X).toList.flatMap fun x => alternatingPaths m x x

theorem trace_gram_pow_paths (J : Matrix X Y ℂ) (m : ℕ) : Matrix.trace ((J*Jᴴ)^m) =
    ((alternatingCycles X Y m).map fun p => (alternatingFactors J p).prod).sum := by
  unfold Matrix.trace alternatingCycles
  simp only [Matrix.diag_apply,gram_pow_entry_paths,List.map_flatMap,listSum_flatMap,Finset.sum_map_toList]

theorem norm_prod_le_mean_power (a : List ℂ) (ha : 0 < a.length) :
    ‖a.prod‖ ≤ ((a.map fun z => ‖z‖^a.length).sum)/(a.length : ℝ) := by
  let n := a.length
  let v (i : Fin n) := ‖a[i]‖
  have hn : (0 : ℝ) < n := by exact_mod_cast ha
  have hSum : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_inv_cancel₀ hn.ne']
  have h := Real.geom_mean_le_arith_mean_weighted (s := (univ : Finset (Fin n)))
    (fun _ => (n : ℝ)⁻¹) (fun i => v i ^ n)
    (fun _ _ => inv_nonneg.mpr hn.le) hSum (fun _ _ => by positivity)
  have he (i : Fin n) : (v i^n)^((n : ℝ)⁻¹) = v i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),mul_inv_cancel₀ hn.ne',Real.rpow_one]
  simp only [he,← mul_sum] at h
  have hFn : List.ofFn (fun i : Fin n => a[i]) = a := List.ofFn_getElem
  rw [← hFn,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,norm_prod]
  change (∏ i : Fin n, v i) ≤ _
  exact h.trans_eq (by simp only [List.length_ofFn,Function.comp_apply]; rw [div_eq_mul_inv,mul_comm])

theorem incidenceCycle (J : Matrix X Y ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖Matrix.trace ((J*Jᴴ)^m)‖ ≤ ((alternatingCycles X Y m).map fun p =>
      (((alternatingFactors J p).map fun z => ‖z‖^(2*m)).sum)/((2*m : ℕ) : ℝ)).sum := by
  rw [trace_gram_pow_paths]
  refine (listSum_norm _).trans ?_
  rw [List.map_map]
  apply listSum_map_le
  intro p hp
  have hlen : p.length = m := by
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
    exact alternatingPaths_length hx
  have h := norm_prod_le_mean_power (alternatingFactors J p) (by rw [alternatingFactors_length,hlen]; omega)
  simpa only [Function.comp_apply,alternatingFactors_length,hlen] using h

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def cycleLetters {r : ℕ} (axis : Fin r → Bool) : List (SignedLetter r) :=
  (List.ofFn fun i => SignedLetter.mk i (axis i) true).reverse

theorem cycleLetters_indices {r : ℕ} (axis : Fin r → Bool) :
    ((cycleLetters axis).map SignedLetter.index).Nodup := by
  simp only [cycleLetters,List.map_reverse,List.map_ofFn,Function.comp_apply,List.nodup_reverse]
  exact List.nodup_ofFn_ofInjective Function.injective_id

def cycleRow (axis : Bool) (g : M.Point ℤ) : M.IncidenceRow :=
  if axis then M.incidenceRowX g else M.incidenceRowY g

def cycleCoord (axis : Bool) (g : M.Point ℤ) : ℤ :=
  g.coord (if axis then M.yIndex else M.xIndex)

def cycleMove (axis : Bool) (a : ℤ) : M.Point ℤ :=
  if axis then M.yAxis a else M.xAxis a

theorem cycleMove_of_row {axis : Bool} {g h : M.Point ℤ}
    (hrow : M.cycleRow axis g = M.cycleRow axis h) :
    M.cycleMove axis (M.cycleCoord axis h-M.cycleCoord axis g)*g = h := by
  cases axis
  · obtain ⟨a,ha⟩ := (M.incidenceRowY_eq_iff_exists_leftX g h).mp hrow
    have hc := congrArg (fun v : M.Point ℤ => v.coord M.xIndex) ha
    rw [M.mul_coord_weight_one _ _ M.xWeight] at hc
    change (if M.xIndex = M.xIndex then a else 0)+g.coord M.xIndex = h.coord M.xIndex at hc
    simp only [if_true] at hc
    change M.xAxis (h.coord M.xIndex-g.coord M.xIndex)*g = h
    rw [show h.coord M.xIndex-g.coord M.xIndex = a by omega]
    exact ha
  · obtain ⟨a,ha⟩ := (M.incidenceRowX_eq_iff_exists_leftY g h).mp hrow
    have hc := congrArg (fun v : M.Point ℤ => v.coord M.yIndex) ha
    rw [M.mul_coord_weight_one _ _ M.yWeight] at hc
    change (if M.yIndex = M.yIndex then a else 0)+g.coord M.yIndex = h.coord M.yIndex at hc
    simp only [if_true] at hc
    change M.yAxis (h.coord M.yIndex-g.coord M.yIndex)*g = h
    rw [show h.coord M.yIndex-g.coord M.yIndex = a by omega]
    exact ha

theorem cycleWord_apply {r : ℕ} (axis : Fin r → Bool) (z : Fin r → ℤ)
    (p : Fin (r+1) → M.Point ℤ)
    (hp : ∀ i : Fin r, M.cycleMove (axis i) (z i)*p i.castSucc = p i.succ) :
    M.wordPoint (cycleLetters axis) z * p 0 = p (Fin.last r) := by
  have hword : M.wordPoint (cycleLetters axis) z =
      ((List.ofFn fun i => M.cycleMove (axis i) (z i)).reverse).prod := by
    simp [wordPoint,cycleLetters,signedWordValue,List.map_ofFn,SignedLetter.value,cycleMove]
    rfl
  rw [hword]
  clear hword
  induction r with
  | zero =>
    simp only [List.ofFn_zero,List.reverse_nil,List.prod_nil,one_mul,Fin.last_zero]
  | succ r ih =>
    rw [List.ofFn_succ', List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append,List.prod_cons,mul_assoc]
    have hprev := ih (fun i => axis i.castSucc) (fun i => z i.castSucc)
      (fun i => p i.castSucc) (fun i => by simpa only [Fin.castSucc_succ] using hp i.castSucc)
    rw [Fin.castSucc_zero] at hprev
    rw [hprev]
    simpa only [Fin.succ_last] using hp (Fin.last r)

/-- Closed paths with a fixed first edge and with all horizontal coordinates in a fixed window. -/
def RootedCycles {r : ℕ} (axis : Fin r → Bool) (root : M.Point ℤ) (B t : ℝ) :=
  { p : Fin (r+1) → M.Point ℤ //
    p 0 = root ∧ p (Fin.last r) = root ∧
    (∀ i : Fin r, M.cycleRow (axis i) (p i.castSucc) = M.cycleRow (axis i) (p i.succ)) ∧
    ∀ (i : Fin (r+1)) (a : Bool), |(M.cycleCoord a (p i) : ℝ)| ≤ B*t }

def cycleIncrements {r : ℕ} {axis : Fin r → Bool} {root : M.Point ℤ} {B t : ℝ}
    (p : M.RootedCycles axis root B t) (i : Fin r) : ℤ :=
  M.cycleCoord (axis i) (p.val i.succ)-M.cycleCoord (axis i) (p.val i.castSucc)

theorem cycleIncrements_injective {r : ℕ} {axis : Fin r → Bool} {root : M.Point ℤ} {B t : ℝ} :
    Function.Injective (M.cycleIncrements (axis := axis) (root := root) (B := B) (t := t)) := by
  intro p q he
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact p.property.1.trans q.property.1.symm
  | succ i ih =>
    rw [← M.cycleMove_of_row (p.property.2.2.1 i),← M.cycleMove_of_row (q.property.2.2.1 i)]
    change M.cycleMove (axis i) (M.cycleIncrements p i)*p.val i.castSucc =
      M.cycleMove (axis i) (M.cycleIncrements q i)*q.val i.castSucc
    rw [congrFun he i,ih]

theorem cycleIncrements_in_wordBox {r : ℕ} {axis : Fin r → Bool} {root : M.Point ℤ} {B t : ℝ}
    (p : M.RootedCycles axis root B t) :
    M.cycleIncrements p ∈ (wordBox r t (2*B)).filter
      (fun z => M.wordPoint (cycleLetters axis) z = 1) := by
  apply mem_filter.mpr
  constructor
  · simp only [wordBox,Fintype.mem_piFinset,mem_Icc,← abs_le]
    intro i
    have h : |(M.cycleIncrements p i : ℝ)| ≤ (2*B)*t := by
      simp only [cycleIncrements,Int.cast_sub]
      refine (abs_sub _ _).trans ?_
      linarith [p.property.2.2.2 i.succ (axis i),p.property.2.2.2 i.castSucc (axis i)]
    exact (Int.le_floor).mpr (by simpa only [Int.cast_abs] using h)
  · have h := M.cycleWord_apply axis (M.cycleIncrements p) p.val
      (fun i => M.cycleMove_of_row (p.property.2.2.1 i))
    rw [p.property.1,p.property.2.1] at h
    exact mul_right_cancel (h.trans (one_mul root).symm)

variable [M.BracketLaws]

theorem rootedCycles :
    letI := M.finiteIndex
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ {r : ℕ} (axis : Fin r → Bool),
      r₀ ≤ r → ((cycleLetters axis).map SignedLetter.yAxis).IsChain (· ≠ ·) →
      ∀ {B : ℝ}, 0 ≤ B → ∃ C ≥ 0, ∀ {t : ℝ}, 1 ≤ t → ∀ root,
        Finite (M.RootedCycles axis root B t) ∧
        (Nat.card (M.RootedCycles axis root B t) : ℝ) ≤ C*t^r/t^(∑ i : M.Index, M.weight i) := by
  letI := M.finiteIndex
  obtain ⟨r₀,hr₀,hcount⟩ := M.wordCount
  refine ⟨r₀,hr₀,?_⟩
  intro r axis hr ha B hB
  let w := cycleLetters axis
  have hlen : (w.map SignedLetter.yAxis).length = r := by simp [w,cycleLetters]
  obtain ⟨C,hC,hbound⟩ := hcount w (w.map SignedLetter.yAxis) (cycleLetters_indices axis)
    (List.Sublist.refl _) ha (by rw [hlen]; exact hr) (B := 2*B) (by positivity)
  refine ⟨C,hC,?_⟩
  intro t ht root
  let S := (wordBox r t (2*B)).filter (fun z => M.wordPoint w z = 1)
  let f (p : M.RootedCycles axis root B t) : S := ⟨M.cycleIncrements p,M.cycleIncrements_in_wordBox p⟩
  have hf : Function.Injective f := fun p q hpq =>
    M.cycleIncrements_injective (congrArg Subtype.val hpq)
  letI := Fintype.ofInjective f hf
  refine ⟨inferInstance,?_⟩
  have hcard : Nat.card (M.RootedCycles axis root B t) ≤ S.card := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_coe S]
    exact Fintype.card_le_of_injective f hf
  exact (by exact_mod_cast hcard : (Nat.card (M.RootedCycles axis root B t) : ℝ) ≤ S.card).trans
    (hbound ht 1)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def cycleAxis {r : ℕ} (i : Fin r) : Bool := decide (i.val % 2 = 1)

theorem cycleAxis_add {r : ℕ} [NeZero r] (he : 2 ∣ r) (j i : Fin r) :
    cycleAxis (j+i) = decide ((j.val+i.val) % 2 = 1) := by
  simp only [cycleAxis,Fin.val_add,Nat.mod_mod_of_dvd _ he]

theorem evenCycle_chain {r : ℕ} [NeZero r] (he : 2 ∣ r) (j : Fin r) :
    ((cycleLetters (fun i => cycleAxis (j+i))).map SignedLetter.yAxis).IsChain (· ≠ ·) := by
  simp only [cycleLetters,List.map_reverse,List.map_ofFn]
  rw [List.isChain_reverse]
  apply List.isChain_ofFn.mpr
  intro i hi
  simp only [Function.comp_apply,cycleAxis_add he]
  have h : (j.val+i)%2 ≠ (j.val+(i+1))%2 := by omega
  have h₀ : (j.val+i)%2 < 2 := Nat.mod_lt _ (by decide)
  have h₁ : (j.val+(i+1))%2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hI : (j.val+i)%2 = 1
  · have hJ : (j.val+(i+1))%2 ≠ 1 := by omega
    simp [hI,hJ]
  · have hJ : (j.val+(i+1))%2 = 1 := by omega
    simp [hI,hJ]

def CyclicIncidences {r : ℕ} [NeZero r] (B t : ℝ) :=
  { e : Fin r → M.Point ℤ // (∀ i : Fin r,
    M.cycleRow (cycleAxis i) (e i) = M.cycleRow (cycleAxis i) (e (i+1))) ∧
    ∀ (i : Fin r) (a : Bool), |(M.cycleCoord a (e i) : ℝ)| ≤ B*t }

def cycleRotate {r : ℕ} [NeZero r] {B t : ℝ} (j : Fin r) (e : M.CyclicIncidences B t) :
    M.RootedCycles (fun i => cycleAxis (j+i)) (e.val j) B t := by
  let p (i : Fin (r+1)) := e.val (j+Fin.ofNat r i.val)
  refine ⟨p,?_,?_,?_,?_⟩
  · simp [p]
  · simp [p]
  · intro i
    have h1 : Fin.ofNat r 1 = 1 := rfl
    have hcast : Fin.ofNat r i.succ.val = i+1 := by
      change Fin.ofNat r (i.val+1) = i+1
      rw [← Fin.add_ofNat, h1]
    simpa only [p,Fin.val_castSucc,Fin.ofNat_val_eq_self,hcast,← add_assoc] using e.property.1 (j+i)
  · intro i a
    exact e.property.2 _ a

theorem cycleRotate_injective {r : ℕ} [NeZero r] {B t : ℝ} (j : Fin r) (g : M.Point ℤ) :
    Function.Injective (fun e : { e : M.CyclicIncidences B t // e.val j = g } =>
      (M.cycleRotate j e.val).val) := by
  intro e f h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi := congrFun h (i-j).castSucc
  change e.val.val (j+Fin.ofNat r (i-j).castSucc.val) =
    f.val.val (j+Fin.ofNat r (i-j).castSucc.val) at hi
  simpa only [Fin.val_castSucc,Fin.ofNat_val_eq_self,add_comm j (i-j),sub_add_cancel] using hi

variable [M.BracketLaws]

theorem cyclicIncidences_count :
    letI := M.finiteIndex
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ {r : ℕ} [NeZero r], 2 ∣ r → r₀ ≤ r →
      ∀ {B : ℝ}, 0 ≤ B → ∃ C ≥ 0, ∀ {t : ℝ}, 1 ≤ t →
      ∀ (j : Fin r) (g : M.Point ℤ),
        Finite {e : M.CyclicIncidences (r := r) B t // e.val j = g} ∧
        (Nat.card {e : M.CyclicIncidences (r := r) B t // e.val j = g} : ℝ)
          ≤ C*t^r/t^(∑ i : M.Index, M.weight i) := by
  letI := M.finiteIndex
  obtain ⟨r₀,hr₀,hcount⟩ := M.rootedCycles
  refine ⟨r₀,hr₀,?_⟩
  intro r hr he hlength B hB
  let a₀ (i : Fin r) := cycleAxis (0+i)
  let a₁ (i : Fin r) := cycleAxis (1+i)
  obtain ⟨C₀,hC₀,h₀⟩ := hcount a₀ hlength (evenCycle_chain he 0) hB
  obtain ⟨C₁,hC₁,h₁⟩ := hcount a₁ hlength (evenCycle_chain he 1) hB
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left _ _),?_⟩
  intro t ht j g
  let a (i : Fin r) := cycleAxis (j+i)
  have hA (a' : Fin r → Bool) {C : ℝ} (ha' : a = a')
      (h' : Finite (M.RootedCycles a' g B t) ∧
        (Nat.card (M.RootedCycles a' g B t) : ℝ) ≤ C*t^r/t^(∑ i : M.Index, M.weight i))
      (hC : C ≤ max C₀ C₁) :
      Finite {e : M.CyclicIncidences (r := r) B t // e.val j = g} ∧
      (Nat.card {e : M.CyclicIncidences (r := r) B t // e.val j = g} : ℝ)
        ≤ max C₀ C₁*t^r/t^(∑ i : M.Index, M.weight i) := by
    have h' : Finite (M.RootedCycles a g B t) ∧ _ := ha'.symm ▸ h'
    let f (e : {e : M.CyclicIncidences (r := r) B t // e.val j = g}) :
        M.RootedCycles a g B t :=
      let p := M.cycleRotate j e.val
      ⟨p.val,p.property.1.trans e.property,p.property.2.1.trans e.property,p.property.2.2⟩
    have hf : Function.Injective f := by
      intro e e' h
      exact M.cycleRotate_injective j g (congrArg Subtype.val h)
    letI := h'.1
    haveI := Finite.of_injective f hf
    exact ⟨inferInstance, (by exact_mod_cast Nat.card_le_card_of_injective f hf :
      (Nat.card {e : M.CyclicIncidences (r := r) B t // e.val j = g} : ℝ) ≤
        Nat.card (M.RootedCycles a g B t)).trans
      (h'.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)))⟩
  have hr' : 1 < r := by
    obtain ⟨k,hk⟩ := he
    have := NeZero.pos r
    omega
  by_cases hj : j.val % 2 = 0
  · apply hA a₀ _ (h₀ ht g) (le_max_left _ _)
    funext i
    simp only [a,a₀,cycleAxis_add he,Fin.val_zero,zero_add]
    have hpar : (j.val+i.val)%2 = i.val%2 := by omega
    rw [hpar]
    rfl
  · apply hA a₁ _ (h₁ ht g) (le_max_right _ _)
    funext i
    have hone : (1 : Fin r).val = 1 := by
      change 1%r = 1
      exact Nat.mod_eq_of_lt hr'
    simp only [a,a₁,cycleAxis_add he,hone]
    have hpar : (j.val+i.val)%2 = (1+i.val)%2 := by omega
    rw [hpar]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem alternatingPaths_cons_iff {m : ℕ} {x z : X} {a : X × Y × X}
    {p : List (X × Y × X)} :
    a::p ∈ alternatingPaths (m+1) x z ↔ a.1 = x ∧ p ∈ alternatingPaths m a.2.2 z := by
  constructor
  · intro h
    simp only [alternatingPaths,List.mem_flatMap,List.mem_map,mem_toList,mem_univ,true_and] at h
    obtain ⟨y,u,q,hq,he⟩ := h
    obtain ⟨ha,hp⟩ := List.cons.inj he
    subst a p
    exact ⟨rfl,hq⟩
  · rintro ⟨ha,hp⟩
    simp only [alternatingPaths,List.mem_flatMap,List.mem_map,mem_toList,mem_univ,true_and]
    exact ⟨a.2.1,a.2.2,p,hp,by cases a; simp_all⟩

theorem alternatingPaths_nodup (m : ℕ) (x z : X) :
    (alternatingPaths (Y := Y) m x z).Nodup := by
  induction m generalizing x z with
  | zero => by_cases h : x = z <;> simp [alternatingPaths,h]
  | succ m ih =>
    rw [alternatingPaths,List.nodup_flatMap]
    refine ⟨fun y _ => ?_,(univ : Finset Y).nodup_toList.imp ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun u _ => (ih u z).map (fun _ _ he => (List.cons.inj he).2),
        (univ : Finset X).nodup_toList.imp ?_⟩
      intro a b h p ha hb
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨s,_,hs⟩ := List.mem_map.mp hb
      exact h (congrArg (fun e : X × Y × X => e.2.2) (List.cons.inj hs).1).symm
    · intro a b h p ha hb
      obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
      obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨s,_,hs⟩ := List.mem_map.mp hv
      exact h (congrArg (fun e : X × Y × X => e.2.1) (List.cons.inj hs).1).symm

theorem alternatingPaths_first {m : ℕ} {x z : X} {p : List (X × Y × X)}
    (h : p ∈ alternatingPaths m x z) (hp : 0 < p.length) : p[0].1 = x := by
  cases m with
  | zero => have := alternatingPaths_length h; omega
  | succ m =>
    cases p with
    | nil => simp at hp
    | cons a p => exact (alternatingPaths_cons_iff.mp h).1

theorem alternatingCycles_nodup {m : ℕ} (hm : 0 < m) : (alternatingCycles X Y m).Nodup := by
  unfold alternatingCycles
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => alternatingPaths_nodup m x x,(univ : Finset X).nodup_toList.imp ?_⟩
  intro a b hab p ha hb
  have hp : 0 < p.length := alternatingPaths_length ha ▸ hm
  exact hab ((alternatingPaths_first ha hp).symm.trans (alternatingPaths_first hb hp))

theorem alternatingPaths_adjacent {m : ℕ} {x z : X} {p : List (X × Y × X)}
    (h : p ∈ alternatingPaths m x z) (i : ℕ) (hi : i+1 < p.length) :
    (p[i]'(by omega)).2.2 = p[i+1].1 := by
  induction m generalizing x p i with
  | zero => have := alternatingPaths_length h; omega
  | succ m ih =>
    cases p with
    | nil => simp at hi
    | cons a p =>
      have hn := (alternatingPaths_cons_iff.mp h).2
      cases i with
      | zero => exact (alternatingPaths_first hn (by simpa using hi)).symm
      | succ i =>
        have hi' : i+1 < p.length := by simp only [List.length_cons] at hi; omega
        exact ih hn i hi'

theorem alternatingPaths_last {m : ℕ} {x z : X} {p : List (X × Y × X)}
    (h : p ∈ alternatingPaths m x z) (hp : 0 < p.length) : (p[p.length-1]'(by omega)).2.2 = z := by
  induction m generalizing x p with
  | zero => have := alternatingPaths_length h; omega
  | succ m ih =>
    cases p with
    | nil => simp at hp
    | cons a p =>
      have hn := (alternatingPaths_cons_iff.mp h).2
      by_cases he : p = []
      · subst p
        have hm : m = 0 := (alternatingPaths_length hn).symm
        subst m
        simpa [alternatingPaths] using hn
      · have hpos : 0 < p.length := List.length_pos_iff_ne_nil.mpr he
        have hIdx : (a::p).length-1 = (p.length-1)+1 := by simp; omega
        simp only [hIdx,List.getElem_cons_succ]
        exact ih hn hpos

/-- Flatten each Gram factor into its two ordered incidence slots. -/
def pathSlots (p : List (X × Y × X)) : List (X × Y) :=
  p.flatMap fun e => [(e.1,e.2.1),(e.2.2,e.2.1)]

@[simp] theorem pathSlots_length (p : List (X × Y × X)) :
    (pathSlots p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change ([(a.1,a.2.1),(a.2.2,a.2.1)] ++ pathSlots p).length = _
    rw [List.length_append,ih,List.length_cons]
    simp
    omega

theorem pathSlots_index (p : List (X × Y × X)) (i : ℕ) (hi : i < (pathSlots p).length) :
    let e := p[i/2]'(by rw [pathSlots_length] at hi; omega)
    (pathSlots p)[i] = (if i%2 = 0 then e.1 else e.2.2,e.2.1) := by
  induction p generalizing i with
  | nil => simp [pathSlots] at hi
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have hdiv : (i+2)/2 = i/2+1 := by omega
        have hmod : (i+2)%2 = i%2 := by omega
        have hi' : i < (pathSlots p).length := by
          simp only [pathSlots_length,List.length_cons] at hi ⊢
          omega
        change (pathSlots p)[i] = _
        simp only [Nat.succ_eq_add_one,add_assoc,hdiv,hmod,List.getElem_cons_succ]
        exact ih i hi'

theorem pathSlots_injective : Function.Injective (@pathSlots X Y) := by
  intro p q h
  induction p generalizing q with
  | nil =>
    have hlen := congrArg List.length h
    cases q <;> simpa using hlen
  | cons a p ih =>
    cases q with
    | nil => have hlen := congrArg List.length h; simp at hlen
    | cons b q =>
      change (a.1,a.2.1)::(a.2.2,a.2.1)::pathSlots p =
        (b.1,b.2.1)::(b.2.2,b.2.1)::pathSlots q at h
      obtain ⟨h₁,h₂,h₃⟩ := by simpa only [List.cons.injEq] using h
      have hA : a.1 = b.1 := congrArg (fun v : X × Y => v.1) h₁
      have hB : a.2.1 = b.2.1 := congrArg (fun v : X × Y => v.2) h₁
      have hC : a.2.2 = b.2.2 := congrArg (fun v : X × Y => v.1) h₂
      have hab : a = b := Prod.ext hA (Prod.ext hB hC)
      rw [hab,ih h₃]

theorem alternatingFactors_norm_powers (J : Matrix X Y ℂ) (p : List (X × Y × X)) (r : ℕ) :
    (alternatingFactors J p).map (fun z => ‖z‖^r) =
      (pathSlots p).map (fun u => ‖J u.1 u.2‖^r) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [alternatingFactors,pathSlots,List.flatMap_cons,List.map_append,List.map_cons,
      List.map_nil, List.cons_append, List.nil_append,norm_star] at ih ⊢
    rw [ih]

def pathSlot {m : ℕ} (p : List (X × Y × X)) (hp : p.length = m) (i : Fin (2*m)) : X × Y :=
  (pathSlots p)[i.val]'(by rw [pathSlots_length,hp]; exact i.isLt)

theorem pathSlot_index {m : ℕ} (p : List (X × Y × X)) (hp : p.length = m) (i : Fin (2*m)) :
    let e := p[i.val/2]'(by have := i.isLt; omega)
    pathSlot p hp i = (if i.val%2 = 0 then e.1 else e.2.2,e.2.1) :=
  pathSlots_index p _ _

theorem pathSlot_even_link {m : ℕ} [NeZero (2*m)] {p : List (X × Y × X)}
    (hp : p.length = m) (i : Fin (2*m)) (hi : i.val%2 = 0) :
    (pathSlot p hp i).2 = (pathSlot p hp (i+1)).2 := by
  have hm := NeZero.pos (2*m)
  have h₁ : (1 : Fin (2*m)).val = 1 := by
    change 1%(2*m) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnext : (i+1).val = i.val+1 := by
    rw [Fin.val_add,h₁,Nat.mod_eq_of_lt]
    have := i.isLt
    omega
  have hdiv : (i+1).val/2 = i.val/2 := by rw [hnext]; omega
  simp only [pathSlot_index,hdiv]

theorem pathSlot_odd_link {m : ℕ} [NeZero (2*m)] {x : X} {p : List (X × Y × X)}
    (hc : p ∈ alternatingPaths m x x) (i : Fin (2*m)) (hi : i.val%2 = 1) :
    (pathSlot p (alternatingPaths_length hc) i).1 =
      (pathSlot p (alternatingPaths_length hc) (i+1)).1 := by
  have hp := alternatingPaths_length hc
  have hm := NeZero.pos (2*m)
  have h₁ : (1 : Fin (2*m)).val = 1 := by
    change 1%(2*m) = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [pathSlot_index,show ¬ i.val%2 = 0 by omega,ite_false]
  by_cases hEnd : i.val+1 < 2*m
  · have hnext : (i+1).val = i.val+1 := by rw [Fin.val_add,h₁,Nat.mod_eq_of_lt hEnd]
    have hdiv : (i+1).val/2 = i.val/2+1 := by rw [hnext]; omega
    have hEven : (i+1).val%2 = 0 := by rw [hnext]; omega
    simp only [hEven,ite_true,hdiv]
    exact alternatingPaths_adjacent hc (i.val/2) (by omega)
  · have hEnd' : i.val+1 = 2*m := by have := i.isLt; omega
    have hnext : (i+1).val = 0 := by rw [Fin.val_add,h₁,hEnd',Nat.mod_self]
    have hdiv : i.val/2 = p.length-1 := by omega
    simp only [hnext,Nat.zero_mod,ite_true,Nat.zero_div,hdiv]
    exact (alternatingPaths_last hc (by omega)).trans (alternatingPaths_first hc (by omega)).symm

theorem pathSlot_injective {m : ℕ} {p q : List (X × Y × X)} (hp : p.length = m)
    (hq : q.length = m) (h : ∀ i, pathSlot p hp i = pathSlot q hq i) : p = q := by
  apply pathSlots_injective
  apply List.ext_getElem
  · simp [hp,hq]
  · intro i hi _
    have hi' : i < 2*m := by simpa [hp] using hi
    exact h ⟨i,hi'⟩

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

/-- Sum a nonnegative edge weight over finitely many walks, charging each occurrence
to its slot and edge. The same bound on the fiber cardinality applies to every slot. -/
theorem sum_cycle_edge_weights {W G : Type*} {r : ℕ} (walks : Finset W) (edges : Finset G)
    (edge : W → Fin r → G) (hEdge : ∀ w ∈ walks, ∀ i, edge w i ∈ edges)
    (weight : G → ℝ) (hPos : ∀ g ∈ edges, 0 ≤ weight g) {L : ℝ}
    (hCount : ∀ i g, g ∈ edges → ((walks.filter fun w => edge w i = g).card : ℝ) ≤ L) :
    (∑ w ∈ walks, ∑ i, weight (edge w i)) ≤ r*(L*(∑ g ∈ edges, weight g)) := by
  rw [sum_comm]
  have h (i : Fin r) : (∑ w ∈ walks, weight (edge w i)) ≤ L*(∑ g ∈ edges, weight g) := by
    rw [← sum_fiberwise_of_maps_to (fun w hw => hEdge w hw i),mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hFiber : (∑ w ∈ walks.filter (fun w => edge w i = g), weight (edge w i)) =
        ((walks.filter fun w => edge w i = g).card : ℝ)*weight g := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun w hw => congrArg weight (mem_filter.mp hw).2
    rw [hFiber]
    exact mul_le_mul_of_nonneg_right (hCount i g hg) (hPos g hg)
  exact (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])

theorem cycle_avg_bound {W G : Type*} {r : ℕ} (hr : 0 < r) (walks : Finset W) (edges : Finset G)
    (edge : W → Fin r → G) (hEdge : ∀ w ∈ walks, ∀ i, edge w i ∈ edges)
    (weight : G → ℝ) (hPos : ∀ g ∈ edges, 0 ≤ weight g) {L : ℝ}
    (hCount : ∀ i g, g ∈ edges → ((walks.filter fun w => edge w i = g).card : ℝ) ≤ L) :
    (∑ w ∈ walks, (∑ i, weight (edge w i))/(r : ℝ)) ≤ L*(∑ g ∈ edges, weight g) := by
  rw [← sum_div,div_le_iff₀ (Nat.cast_pos.mpr hr),mul_comm]
  exact sum_cycle_edge_weights walks edges edge hEdge weight hPos hCount

theorem double_incidence_power {S G : Type*} [Fintype S] {r : ℕ}
    (edges : Finset G) (s : S → ℝ) (J : G → ℝ) {C μ : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (h : (∑ i, s i^r) ≤ C*(μ*(∑ g ∈ edges, J g^r))) :
    (∑ i, s i^(2*r)) ≤ C^2*(μ*edges.card)*(μ*(∑ g ∈ edges, J g^(2*r))) := by
  have h₀ : (∑ i, s i^r) ≥ 0 := sum_nonneg fun i _ => pow_nonneg (hs i) _
  have h₁ : (∑ i, s i^(2*r)) ≤ (∑ i, s i^r)^2 := by
    rw [pow_two,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm 2 r,pow_mul,pow_two]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => pow_nonneg (hs i) _) (mem_univ i)) (pow_nonneg (hs i) _)
  have h₂ : (∑ g ∈ edges, J g^r)^2 ≤ (edges.card : ℝ)*(∑ g ∈ edges, J g^(2*r)) := by
    simpa only [← pow_mul,Nat.mul_comm r 2] using (sq_sum_le_card_mul_sum_sq (s := edges) (f := fun g => J g^r))
  calc
    _ ≤ (∑ i, s i^r)^2 := h₁
    _ ≤ (C*(μ*(∑ g ∈ edges, J g^r)))^2 := pow_le_pow_left₀ h₀ h 2
    _ = (C^2*μ^2)*(∑ g ∈ edges, J g^r)^2 := by ring
    _ ≤ (C^2*μ^2)*((edges.card : ℝ)*(∑ g ∈ edges, J g^(2*r))) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem norm_gram_trace_singular_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (J : Matrix X Y ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖Matrix.trace ((J*Jᴴ)^m)‖ =
      ∑ i : SingularIndex (EuclideanSpace ℂ Y), J.toEuclideanLin.singularValues i^(2*m) := by
  let A := J.toEuclideanLin
  have hGram : ((J*Jᴴ)^m).toEuclideanLin = (A ∘ₗ A.adjoint)^m := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_pow,
      Matrix.toLin_mul _ (EuclideanSpace.basisFun Y ℂ).toBasis]
    change (A ∘ₗ (Jᴴ).toEuclideanLin)^m = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hTrace := Matrix.trace_toLin_eq ((J*Jᴴ)^m) (EuclideanSpace.basisFun X ℂ).toBasis
  change LinearMap.trace ℂ (EuclideanSpace ℂ X) (((J*Jᴴ)^m).toEuclideanLin) =
    Matrix.trace ((J*Jᴴ)^m) at hTrace
  rw [← hTrace,hGram,trace_mul_adjoint_pow A hm,trace_adjoint_mul_pow,
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg]
  exact sum_nonneg fun i _ => pow_nonneg (A.singularValues_nonneg i) _

theorem opNorm_pow_le_singularSum {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] F) {r : ℕ} (hr : 0 < r) :
    ‖A.toContinuousLinearMap‖^r ≤ ∑ i : SingularIndex E, A.singularValues i^r := by
  rw [norm_eq_first_singularValue]
  by_cases h : 0 < Module.finrank ℂ E
  · let i : SingularIndex E := ⟨0,h⟩
    have hi : i.val = 0 := rfl
    rw [← hi]
    exact single_le_sum (s := univ) (f := fun j : SingularIndex E => A.singularValues j^r)
      (fun j _ => pow_nonneg (A.singularValues_nonneg j) _) (mem_univ i)
  · have hzero : A.singularValues 0 = 0 := A.singularValues_eq_zero_iff_le_finrank_range.mpr
      ((LinearMap.finrank_range_le A).trans (Nat.le_of_not_gt h))
    rw [hzero,zero_pow hr.ne']
    exact sum_nonneg fun i _ => pow_nonneg (A.singularValues_nonneg i) _

theorem norm_from_support_power {G : Type*} (S : Finset G) (J : G → ℂ)
    {r : ℕ} (hr : 0 < r) {a A C μ : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hJ : ∀ g ∈ S, ‖J g‖ ≤ A)
    (hPower : a^r ≤ C*(μ*(∑ g ∈ S, ‖J g‖^r))) :
    a ≤ C^(1/(r : ℝ))*A*(μ*(S.filter fun g => J g ≠ 0).card)^(1/(r : ℝ)) := by
  let T := S.filter fun g => J g ≠ 0
  let ν := μ*T.card
  have hv : 0 ≤ ν := mul_nonneg hμ (by positivity)
  have hSub : T ⊆ S := filter_subset _ _
  have hSum : (∑ g ∈ S, ‖J g‖^r) ≤ A^r*T.card := by
    rw [← sum_subset hSub (f := fun g => ‖J g‖^r)]
    · exact (sum_le_sum fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hJ g (hSub hg)) r).trans_eq
        (by rw [sum_const,nsmul_eq_mul,mul_comm])
    · intro g hg hng
      have hz : J g = 0 := by by_contra h; exact hng (mem_filter.mpr ⟨hg,h⟩)
      simp [hz,zero_pow hr.ne']
  have h₁ : a^r ≤ (C*A^r)*ν := by
    refine hPower.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hμ) hC).trans_eq ?_)
    dsimp [ν]
    ring
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h₂ := (Real.le_rpow_inv_iff_of_pos ha (mul_nonneg (mul_nonneg hC (pow_nonneg hA _)) hv) hr').mpr
    (by simpa only [Real.rpow_natCast] using h₁)
  rw [Real.mul_rpow (mul_nonneg hC (pow_nonneg hA _)) hv,Real.mul_rpow hC (pow_nonneg hA _),
    Real.pow_rpow_inv_natCast hA hr.ne'] at h₂
  simpa only [one_div] using h₂

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

def IncidenceSlot (S : Finset (M.Point ℤ)) (x y : M.IncidenceRow) :=
  ∃ g ∈ S, M.incidenceRowX g = x ∧ M.incidenceRowY g = y

def pointOfSlot (S : Finset (M.Point ℤ)) (x y : M.IncidenceRow) : M.Point ℤ :=
  if h : M.IncidenceSlot S x y then h.choose else 1

theorem pointOfSlot_spec {S : Finset (M.Point ℤ)} {x y : M.IncidenceRow}
    (h : M.IncidenceSlot S x y) :
    M.pointOfSlot S x y ∈ S ∧
      M.incidenceRowX (M.pointOfSlot S x y) = x ∧ M.incidenceRowY (M.pointOfSlot S x y) = y := by
  simpa only [pointOfSlot,dif_pos h] using h.choose_spec

theorem incidenceEntry_of_slot {S : Finset (M.Point ℤ)} {x y : M.IncidenceRow}
    (J : M.Point ℤ → ℂ) (t : ℝ) (h : M.IncidenceSlot S x y) :
    M.incidenceEntry S J t x y = J (M.pointOfSlot S x y)/(t : ℂ) := by
  obtain ⟨hg,hx,hy⟩ := M.pointOfSlot_spec h
  have he := M.incidenceEntry_eq_nonzero_slot S J t hg
  rw [hx,hy] at he
  exact he

def supportedPaths (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (m : ℕ) : Finset (List (X × Y × X)) :=
  (alternatingCycles X Y m).toFinset.filter fun p =>
    ∀ u ∈ pathSlots p, M.IncidenceSlot S (rowX u.1) (rowY u.2)

theorem supportedPath_start {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ}
    (p : M.supportedPaths S rowX rowY m) : ∃ x, p.val ∈ alternatingPaths m x x :=
  let ⟨x,_,hx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (mem_filter.mp p.property).1)
  ⟨x,hx⟩

theorem supportedPath_length {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ}
    (p : M.supportedPaths S rowX rowY m) : p.val.length = m := by
  obtain ⟨_,hx⟩ := M.supportedPath_start p
  exact alternatingPaths_length hx

def supportedPathEdge {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ} (p : M.supportedPaths S rowX rowY m)
    (i : Fin (2*m)) : M.Point ℤ :=
  let u := pathSlot p.val (M.supportedPath_length p) i
  M.pointOfSlot S (rowX u.1) (rowY u.2)

theorem supportedPathEdge_spec {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ} (p : M.supportedPaths S rowX rowY m) (i : Fin (2*m)) :
    let u := pathSlot p.val (M.supportedPath_length p) i
    M.supportedPathEdge p i ∈ S ∧ M.incidenceRowX (M.supportedPathEdge p i) = rowX u.1 ∧
      M.incidenceRowY (M.supportedPathEdge p i) = rowY u.2 := by
  apply M.pointOfSlot_spec
  exact (mem_filter.mp p.property).2 _ (List.getElem_mem _)

def supportedPathCycle {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ} [NeZero (2*m)] {B t : ℝ}
    (hB : ∀ g ∈ S, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t)
    (p : M.supportedPaths S rowX rowY m) : M.CyclicIncidences (r := 2*m) B t := by
  refine ⟨M.supportedPathEdge p,fun i => ?_,fun i a => hB _ (M.supportedPathEdge_spec p i).1 a⟩
  obtain ⟨x,hx⟩ := M.supportedPath_start p
  obtain ⟨_,hX,hY⟩ := M.supportedPathEdge_spec p i
  obtain ⟨_,hX',hY'⟩ := M.supportedPathEdge_spec p (i+1)
  by_cases he : i.val%2=0
  · have hAxis : cycleAxis i = false := by simp [cycleAxis,show i.val%2 ≠ 1 by omega]
    simp only [hAxis,cycleRow,Bool.false_eq_true,ite_false]
    rw [hY,hY',pathSlot_even_link _ i he]
  · have ho : i.val%2=1 := by omega
    have hAxis : cycleAxis i = true := by simp [cycleAxis,ho]
    simp only [hAxis,cycleRow,ite_true]
    rw [hX,hX',pathSlot_odd_link hx i ho]

theorem supportedPathCycle_injective {S : Finset (M.Point ℤ)} {rowX : X → M.IncidenceRow}
    {rowY : Y → M.IncidenceRow} {m : ℕ} [NeZero (2*m)] {B t : ℝ}
    (hB : ∀ g ∈ S, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t)
    (hX : Function.Injective rowX) (hY : Function.Injective rowY) :
    Function.Injective (M.supportedPathCycle (rowX := rowX) (rowY := rowY) (m := m) hB) := by
  intro p q h
  apply Subtype.ext
  apply pathSlot_injective (M.supportedPath_length p) (M.supportedPath_length q)
  intro i
  have he := congrFun (congrArg Subtype.val h) i
  change M.supportedPathEdge p i = M.supportedPathEdge q i at he
  obtain ⟨_,hpX,hpY⟩ := M.supportedPathEdge_spec p i
  obtain ⟨_,hqX,hqY⟩ := M.supportedPathEdge_spec q i
  exact Prod.ext (hX (hpX.symm.trans ((congrArg M.incidenceRowX he).trans hqX)))
    (hY (hpY.symm.trans ((congrArg M.incidenceRowY he).trans hqY)))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem unsupported_product_zero (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (J : M.Point ℤ → ℂ) (t : ℝ) (p : List (X × Y × X))
    (h : ¬ ∀ u ∈ pathSlots p, M.IncidenceSlot S (rowX u.1) (rowY u.2)) :
    (alternatingFactors (fun x y => M.incidenceEntry S J t (rowX x) (rowY y)) p).prod = 0 := by
  push_neg at h
  obtain ⟨u,hu,hNo⟩ := h
  have hz := M.incidenceEntry_eq_zero_of_no_edge S J t _ _ hNo
  apply List.prod_eq_zero
  unfold pathSlots at hu
  unfold alternatingFactors
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp hu
  refine List.mem_flatMap.mpr ⟨e,he,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu ⊢
  rcases hu with hu | hu
  · exact Or.inl (by simpa [hu] using hz.symm)
  · exact Or.inr (by simpa [hu] using congrArg star hz.symm)

theorem supportedTrace_le {m : ℕ} (hm : 0 < m) (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (J : M.Point ℤ → ℂ) (t : ℝ) :
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S J t (rowX x) (rowY y)
    ‖Matrix.trace ((H*Hᴴ)^m)‖ ≤ ∑ p : M.supportedPaths S rowX rowY m,
      (∑ i, ‖J (M.supportedPathEdge p i)/(t : ℂ)‖^(2*m))/((2*m : ℕ) : ℝ) := by
  intro H
  let W := alternatingCycles X Y m
  let A := M.supportedPaths S rowX rowY m
  let f (p : List (X × Y × X)) := (alternatingFactors H p).prod
  have hSum : Matrix.trace ((H*Hᴴ)^m) = ∑ p ∈ A, f p := by
    rw [trace_gram_pow_paths]
    change (W.map f).sum = ∑ p ∈ A, f p
    have h₁ : (W.map f).sum = ∑ p ∈ W.toFinset, f p := by
      rw [Finset.sum_eq_multiset_sum,List.toFinset_val,List.dedup_eq_self.mpr (alternatingCycles_nodup hm)]
      rfl
    rw [h₁]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnp
    apply M.unsupported_product_zero
    exact fun h => hnp (mem_filter.mpr ⟨hp,h⟩)
  rw [hSum,← sum_attach]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  have hlen := M.supportedPath_length p
  have hlen' : (alternatingFactors H p.val).length = 2*m := by rw [alternatingFactors_length,hlen]
  have hAm := norm_prod_le_mean_power (alternatingFactors H p.val) (by rw [hlen']; omega)
  have hEnum : ((alternatingFactors H p.val).map fun z => ‖z‖^(2*m)).sum =
      ∑ i, ‖J (M.supportedPathEdge p i)/(t : ℂ)‖^(2*m) := by
    rw [alternatingFactors_norm_powers]
    let g (u : X × Y) : ℝ := ‖H u.1 u.2‖^(2*m)
    have hPrem : (List.ofFn (pathSlot p.val hlen)) = pathSlots p.val := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj _
        simp only [List.getElem_ofFn,pathSlot]
    rw [← hPrem,List.map_ofFn,List.sum_ofFn]
    refine sum_congr rfl fun i _ => ?_
    have hu : M.IncidenceSlot S (rowX (pathSlot p.val hlen i).1) (rowY (pathSlot p.val hlen i).2) :=
      (mem_filter.mp p.property).2 _ (List.getElem_mem _)
    change ‖M.incidenceEntry S J t _ _‖^(2*m) = _
    rw [M.incidenceEntry_of_slot J t hu]
    rfl
  simpa only [f,hlen',hEnum] using hAm

variable [M.BracketLaws]

theorem incidenceSchatten {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) :
    ∃ m ≥ 4, ∃ C ≥ 0, ∀ {X Y : Type*} [Fintype X] [Fintype Y], ∀ {t : ℝ}, 1 ≤ t →
    ∀ (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ),
    (∀ g ∈ S, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t) →
    (t^M.homogeneousDimension)⁻¹*S.card ≤ W →
    ∀ (rowX : X → M.IncidenceRow) (rowY : Y → M.IncidenceRow),
    Function.Injective rowX → Function.Injective rowY →
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S J t (rowX x) (rowY y)
    let A := H.toEuclideanLin
    (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*m)) ≤
      C*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*m))) ∧
    (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*(2*m))) ≤
      C^2*W*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*(2*m)))) ∧
    ‖A.toContinuousLinearMap‖^(2*(2*m)) ≤
      C^2*W*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*(2*m)))) := by
  obtain ⟨r₀,_,hCount⟩ := M.cyclicIncidences_count
  let m := max 4 r₀
  have hm : 0 < m := (by decide : 0 < 4).trans_le (le_max_left _ _)
  letI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨C,hC,hCount⟩ := hCount (r := 2*m) (dvd_mul_right 2 m)
    ((le_max_right _ _).trans (show m ≤ 2*m by omega)) hB
  refine ⟨m,le_max_left _ _,C,hC,?_⟩
  intro X Y fX fY t ht S J hBounds hMass rowX rowY hX hY H A
  let μ := (t^M.homogeneousDimension)⁻¹
  let P := M.supportedPaths S rowX rowY m
  let weight (g : M.Point ℤ) := ‖J g/(t : ℂ)‖^(2*m)
  have hf (i : Fin (2*m)) (g : M.Point ℤ) (hg : g ∈ S) :
      (((univ : Finset P).filter fun p => M.supportedPathEdge p i = g).card : ℝ) ≤
        C*t^(2*m)/t^M.homogeneousDimension := by
    let T := (univ : Finset P).filter fun p => M.supportedPathEdge p i = g
    let Q := {e : M.CyclicIncidences (r := 2*m) B t // e.val i = g}
    let f (p : T) : Q := ⟨M.supportedPathCycle hBounds p.val,(mem_filter.mp p.property).2⟩
    have hf : Function.Injective f := fun x y he => Subtype.ext
      (M.supportedPathCycle_injective hBounds hX hY (congrArg Subtype.val he))
    obtain ⟨hFinite,hCard⟩ := hCount ht i g
    letI := hFinite
    have h₀ := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h₀
    exact (Nat.cast_le.mpr h₀ : (T.card : ℝ) ≤ Nat.card Q).trans hCard
  have hA : (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*m)) ≤
      C*(μ*(∑ g ∈ S, ‖J g‖^(2*m))) := by
    rw [← norm_gram_trace_singular_sum H hm]
    refine (M.supportedTrace_le hm S rowX rowY J t).trans ?_
    refine (cycle_avg_bound (by omega) (univ : Finset P) S M.supportedPathEdge
      (fun p _ i => (M.supportedPathEdge_spec p i).1) weight
      (fun g _ => by dsimp [weight]; positivity) hf).trans_eq ?_
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
    simp only [weight,norm_div,Complex.norm_real,Real.norm_of_nonneg ht'.le,div_pow,← sum_div,μ]
    field_simp
  have hDouble := double_incidence_power (r := 2*m) (μ := μ) S
    (fun i : SingularIndex (EuclideanSpace ℂ Y) => A.singularValues i) (fun g => ‖J g‖)
    (fun i => A.singularValues_nonneg i) hC (by dsimp [μ]; positivity) hA
  have hFinal : (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*(2*m))) ≤
      C^2*W*(μ*(∑ g ∈ S, ‖J g‖^(2*(2*m)))) := by
    refine hDouble.trans ?_
    gcongr
  exact ⟨hA,hFinal,(opNorm_pow_le_singularSum A (by omega)).trans hFinal⟩

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions

/-- The rectangle estimate obtained by testing at exponent r and keeping the
weaker exponent for the later kernel estimates at 2r. -/
theorem rectangle_power_bound {r p Z C U : ℝ} (hr : 1 < r) (hp : 0 ≤ p) (hZ : 0 ≤ Z)
    (hC : 0 ≤ C) (hU : Z ≤ U)
    (hTest : p ≤ C*p^(1/r)*Real.sqrt Z) :
    p ≤ (C^((1-1/r)⁻¹) * (max 1 U)^((2*(1-1/r))⁻¹-(1/2+1/(2*r)))) *
      Z^(1/2+1/(2*r)) := by
  let α : ℝ := 1-1/r
  let a : ℝ := (2*α)⁻¹
  let b : ℝ := 1/2+1/(2*r)
  have hr₀ : 0 < r := by linarith
  have hα : 0 < α := by
    dsimp [α]
    have h := (div_lt_iff₀ hr₀).mpr (show 1 < 1*r by simpa using hr)
    linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : b ≤ a := by
    have he : a-b = (2*r*(r-1))⁻¹ := by dsimp [a,b,α]; field_simp; ring
    have hdiff : 0 ≤ (2*r*(r-1))⁻¹ := by positivity
    linarith
  change p ≤ (C^α⁻¹*(max 1 U)^(a-b))*Z^b
  rcases hp.eq_or_lt with hp | hp
  · rw [← hp]
    positivity
  have h' : p^α ≤ C*Real.sqrt Z := by
    dsimp only [α]
    rw [Real.rpow_sub hp,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    nlinarith only [hTest]
  have h'' := (Real.le_rpow_inv_iff_of_pos hp.le (mul_nonneg hC (Real.sqrt_nonneg Z)) hα).mpr h'
  have hSqrt : (Real.sqrt Z)^α⁻¹ = Z^a := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hZ]
    congr 1
    dsimp [a]
    field_simp
  rw [Real.mul_rpow hC (Real.sqrt_nonneg Z),hSqrt] at h''
  have hPow : Z^a ≤ (max 1 U)^(a-b)*Z^b := by
    rcases hZ.eq_or_lt with hZ | hZ
    · rw [← hZ,Real.zero_rpow (hb.trans_le hab).ne',Real.zero_rpow hb.ne',mul_zero]
    · calc
        Z^a = Z^((a-b)+b) := congrArg (Z^·) (by ring)
        _ = Z^(a-b)*Z^b := Real.rpow_add hZ _ _
        _ ≤ (max 1 U)^(a-b)*Z^b := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hZ.le (hU.trans (le_max_right _ _)) (sub_nonneg.mpr hab))
          (Real.rpow_nonneg hZ.le _)
  calc
    _ ≤ C^α⁻¹*Z^a := h''
    _ ≤ C^α⁻¹*((max 1 U)^(a-b)*Z^b) :=
      mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hC _)
    _ = _ := (mul_assoc _ _ _).symm

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

def rowIndicator {Z : Type*} (E : Finset Z) (ν : ℝ) : EuclideanSpace ℂ Z :=
  WithLp.toLp 2 (fun i => if i ∈ E then (Real.sqrt ν : ℂ) else 0)

theorem rowIndicator_norm {Z : Type*} [Fintype Z] (E : Finset Z) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖rowIndicator E ν‖ = Real.sqrt (ν*E.card) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [rowIndicator,WithLp.ofLp_toLp]
  simp_rw [apply_ite norm, norm_zero, apply_ite (fun x : ℝ => x^2),zero_pow (by decide : 2 ≠ 0),
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hν]
  rw [← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,mul_comm]

theorem incidence_rectangle_pair (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (hX : Function.Injective rowX) (hY : Function.Injective rowY)
    (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y)
    (hx : ∀ g ∈ S, rowX (ix g) = M.incidenceRowX g)
    (hy : ∀ g ∈ S, rowY (iy g) = M.incidenceRowY g)
    (E : Finset X) (F : Finset Y) (hE : ∀ g ∈ S, ix g ∈ E)
    (hF : ∀ g ∈ S, iy g ∈ F) {t : ℝ} (ht : 0 < t) :
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S (fun _ => 1) t (rowX x) (rowY y)
    let ν := (t^M.rowDimension)⁻¹
    inner ℂ (rowIndicator E ν) (H.toEuclideanLin (rowIndicator F ν)) =
      (((t^M.homogeneousDimension)⁻¹*S.card : ℝ) : ℂ) := by
  intro H ν
  let c := (Real.sqrt ν : ℂ)
  let u (x : X) : ℂ := if x ∈ E then c else 0
  let v (y : Y) : ℂ := if y ∈ F then c else 0
  have hInner : inner ℂ (rowIndicator E ν) (H.toEuclideanLin (rowIndicator F ν)) =
      ∑ x, ∑ y, ∑ g ∈ S, if ix g = x ∧ iy g = y then star (u x)*(1/(t : ℂ))*v y else 0 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply']
    change (∑ x, star (u x)*(∑ y, H x y*v y)) = _
    simp_rw [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold H incidenceEntry
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun g hg => ?_
    have hxy : (M.incidenceRowX g = rowX x ∧ M.incidenceRowY g = rowY y) ↔ ix g = x ∧ iy g = y := by
      rw [← hx g hg,← hy g hg,hX.eq_iff,hY.eq_iff]
    simp only [hxy]
    split <;> simp [mul_assoc]
  rw [hInner]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := S)]
  rw [sum_comm (s := (univ : Finset X)) (t := S)]
  have hTerm (g : M.Point ℤ) (hg : g ∈ S) :
      (∑ x : X, ∑ y : Y, if ix g = x ∧ iy g = y then star (u x)*(1/(t : ℂ))*v y else 0) =
        ((t^M.homogeneousDimension)⁻¹ : ℝ) := by
    have heval : (∑ x : X, ∑ y : Y, if ix g = x ∧ iy g = y then star (u x)*(1/(t : ℂ))*v y else 0) =
        star c*(1/(t : ℂ))*c := by
      rw [sum_eq_single (ix g)]
      · rw [sum_eq_single (iy g)]
        · simp only [true_and,ite_true,u,v,hE g hg,hF g hg]
        · intro y _ hne
          simp [Ne.symm hne]
        · simp
      · intro x _ hne
        exact sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · simp
    rw [heval]
    dsimp [c]
    change (starRingEnd ℂ) (Real.sqrt ν : ℂ)*(1/(t : ℂ))*(Real.sqrt ν : ℂ) = _
    rw [Complex.conj_ofReal,one_div,mul_right_comm,← Complex.ofReal_mul,
      Real.mul_self_sqrt (by dsimp [ν]; positivity)]
    change (ν : ℂ)*(t : ℂ)⁻¹ = _
    have hm := M.incidencePointMass_div_rowMass ht
    change (t^M.homogeneousDimension)⁻¹/ν = t⁻¹ at hm
    rw [div_eq_iff (by dsimp [ν]; positivity)] at hm
    rw [mul_comm,← Complex.ofReal_inv,← Complex.ofReal_mul,← hm]
  calc
    _ = ∑ g ∈ S, (((t^M.homogeneousDimension)⁻¹ : ℝ) : ℂ) := by
      exact sum_congr rfl hTerm
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem weightedIncidence {B W U : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hU : 0 ≤ U) :
    ∃ m : ℕ, m ≥ 4 ∧ ∃ D ≥ 0, ∀ {X Y : Type*} [Fintype X] [Fintype Y], ∀ {t : ℝ}, 1 ≤ t →
      ∀ (S : Finset (M.Point ℤ)),
      (∀ g ∈ S, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t) →
      (t^M.homogeneousDimension)⁻¹*S.card ≤ W →
      ∀ (rowX : X → M.IncidenceRow) (rowY : Y → M.IncidenceRow)
        (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y),
      Function.Injective rowX → Function.Injective rowY →
      (∀ g ∈ S, rowX (ix g) = M.incidenceRowX g) →
      (∀ g ∈ S, rowY (iy g) = M.incidenceRowY g) →
      ∀ (E : Finset X) (F : Finset Y),
      let ν := (t^M.rowDimension)⁻¹
      (ν*E.card)*(ν*F.card) ≤ U →
      (t^M.homogeneousDimension)⁻¹*(S.filter fun g => ix g ∈ E ∧ iy g ∈ F).card ≤
        D*((ν*E.card)*(ν*F.card))^(1/2+1/(4*(m : ℝ))) := by
  obtain ⟨m,hm,C,hC,hSchatten⟩ := M.incidenceSchatten hB hW
  let r : ℝ := (2*m : ℕ)
  have hr : 1 < r := by
    have hn : 1 < 2*m := by omega
    change (1 : ℝ) < ((2*m : ℕ) : ℝ)
    exact_mod_cast hn
  let α : ℝ := 1-1/r
  let a : ℝ := (2*α)⁻¹
  let b : ℝ := 1/2+1/(2*r)
  let D := (C^(1/r))^α⁻¹*(max 1 U)^(a-b)
  refine ⟨m,hm,D,by dsimp [D]; positivity,?_⟩
  intro X Y fX fY t ht S hBounds hMass rowX rowY ix iy hX hY hx hy E F ν hZBound
  let T := S.filter fun g => ix g ∈ E ∧ iy g ∈ F
  have hSub : T ⊆ S := filter_subset _ _
  let μ := (t^M.homogeneousDimension)⁻¹
  let p := μ*T.card
  let Z := (ν*E.card)*(ν*F.card)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let H : Matrix X Y ℂ := fun x y => M.incidenceEntry T (fun _ => 1) t (rowX x) (rowY y)
  let A := H.toEuclideanLin
  have hPair := M.incidence_rectangle_pair T rowX rowY hX hY ix iy
    (fun g hg => hx g (hSub hg)) (fun g hg => hy g (hSub hg)) E F
    (fun g hg => (mem_filter.mp hg).2.1) (fun g hg => (mem_filter.mp hg).2.2) ht'
  change inner ℂ (rowIndicator E ν) (A (rowIndicator F ν)) = (p : ℂ) at hPair
  have hTest : p ≤ ‖A.toContinuousLinearMap‖*Real.sqrt Z := by
    have hInner := norm_inner_le_norm (𝕜 := ℂ) (rowIndicator E ν) (A (rowIndicator F ν))
    rw [hPair,Complex.norm_real,Real.norm_of_nonneg hp] at hInner
    refine hInner.trans ?_
    refine (mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm (rowIndicator F ν))
      (norm_nonneg _)).trans_eq ?_
    rw [rowIndicator_norm E hν,rowIndicator_norm F hν,mul_left_comm,
      ← Real.sqrt_mul (mul_nonneg hν (by positivity))]
  have hTmass : μ*T.card ≤ W :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hSub)) hμ).trans hMass
  have hS := (hSchatten ht T (fun _ => 1) (fun g hg => hBounds g (hSub hg)) hTmass rowX rowY hX hY).1
  change (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*m)) ≤ _ at hS
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hS
  have hPow := (opNorm_pow_le_singularSum A (show 0 < 2*m by omega)).trans hS
  have hOp : ‖A.toContinuousLinearMap‖ ≤ C^(1/r)*p^(1/r) := by
    rw [← Real.mul_rpow hC hp,one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (mul_nonneg hC hp) (by linarith : 0 < r)).mpr
    simpa only [r,Real.rpow_natCast] using hPow
  have hRes := rectangle_power_bound hr hp hZ (Real.rpow_nonneg hC _) hZBound
    (hTest.trans (mul_le_mul_of_nonneg_right hOp (Real.sqrt_nonneg Z)))
  change p ≤ D*Z^(1/2+1/(4*(m : ℝ)))
  convert hRes using 3
  dsimp [r]
  push_cast
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

theorem sum_fiber_sq_on_rectangle {G X : Type*} (S T : Finset G) (hT : T ⊆ S)
    (row : G → X) (E : Finset X) (hE : ∀ g ∈ T, row g ∈ E)
    (w : G → ℝ) (hw : ∀ g ∈ S, 0 ≤ w g) (ρ : X → ℝ) (K : ℝ)
    (hFiber : ∀ x ∈ E, ∑ g ∈ S.filter (fun g => row g = x), w g ≤ K^2*ρ x) :
    (∑ g ∈ T, w g) ≤ K^2*(∑ x ∈ E, ρ x) := by
  rw [← sum_fiberwise_of_maps_to hE,mul_sum]
  refine sum_le_sum fun x hx => (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hFiber x hx)
  · intro g hg
    exact mem_filter.mpr ⟨hT (mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
  · intro g hg _
    exact hw g (mem_filter.mp hg).1

theorem finite_weighted_cauchy {G : Type*} (T : Finset G) (μ F : G → ℝ)
    (hμ : ∀ g ∈ T, 0 ≤ μ g) (hF : ∀ g ∈ T, 0 ≤ F g) :
    (∑ g ∈ T, μ g*F g) ≤ Real.sqrt (∑ g ∈ T, μ g) *
      Real.sqrt (∑ g ∈ T, μ g*(F g)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq T (fun g => Real.sqrt (μ g)) (fun g => Real.sqrt (μ g)*F g)
  have h₁ : ∀ g ∈ T, Real.sqrt (μ g)*(Real.sqrt (μ g)*F g) = μ g*F g := by
    intro g hg
    rw [← mul_assoc,Real.mul_self_sqrt (hμ g hg)]
  have h₂ : ∀ g ∈ T, (Real.sqrt (μ g)*F g)^2 = μ g*(F g)^2 := fun g hg =>
    by rw [mul_pow,Real.sq_sqrt (hμ g hg)]
  rw [sum_congr rfl h₁,sum_congr rfl (fun g hg => Real.sq_sqrt (hμ g hg)),
    sum_congr rfl h₂] at h
  have hSq : (Real.sqrt (∑ g ∈ T, μ g)*Real.sqrt (∑ g ∈ T, μ g*(F g)^2))^2 =
      (∑ g ∈ T, μ g)*(∑ g ∈ T, μ g*(F g)^2) := by
    rw [mul_pow,Real.sq_sqrt (sum_nonneg hμ),Real.sq_sqrt]
    exact sum_nonneg fun g hg => mul_nonneg (hμ g hg) (sq_nonneg _)
  exact (sq_le_sq₀ (sum_nonneg fun g hg => mul_nonneg (hμ g hg) (hF g hg)) (by positivity)).mp
    (h.trans_eq hSq.symm)

private theorem sqrt_min_le_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (min a b) ≤ (a*b)^(1/4 : ℝ) := by
  rw [show (a*b)^(1/4 : ℝ) = Real.sqrt (Real.sqrt (a*b)) by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg ha hb)]; norm_num]
  apply Real.sqrt_le_sqrt
  have h : min a b^2 ≤ a*b := calc
    _ = min a b*min a b := sq _
    _ ≤ _ := mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha
  exact Real.le_sqrt_of_sq_le h

theorem restricted_residual_scalar {p K δ D a b s qF rMass : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hqF : 0 ≤ qF) (hMass : 0 ≤ rMass)
    (hTest : s ≤ δ) (hCauchy : s ≤ Real.sqrt qF*Real.sqrt rMass)
    (hFibre : qF ≤ K^2*min a b) (hRectangle : rMass ≤ D*(a*b)^(1/2+1/p)) :
    let τ : ℝ := 1/(2*(p+1))
    s ≤ (Real.sqrt D)^(1-τ)*K^(1-τ)*δ^τ*(a*b)^(1/2+1/(4*p)) := by
  intro τ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : 0 < 1-τ := by
    dsimp [τ]
    have : 1/(2*(p+1)) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  let Z := a*b
  let v : ℝ := 1/2+1/p
  let w : ℝ := 1/2+1/(2*p)
  have hZ : 0 ≤ Z := mul_nonneg ha hb
  have hV : 0 ≤ Z^v := Real.rpow_nonneg hZ _
  have hF : Real.sqrt qF ≤ K*Real.sqrt (min a b) := by
    refine (Real.sqrt_le_sqrt hFibre).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
  have hR : Real.sqrt rMass ≤ Real.sqrt D*Z^(v/2) := by
    refine (Real.sqrt_le_sqrt hRectangle).trans_eq ?_
    rw [Real.sqrt_mul hD]
    congr 1
    change Real.sqrt (Z^v) = _
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hZ]
    congr 1 <;> ring
  have h1 : s ≤ Real.sqrt D*K*Z^w := by
    refine hCauchy.trans ((mul_le_mul hF hR (Real.sqrt_nonneg _) (by positivity)).trans ?_)
    calc
      _ = Real.sqrt D*K*(Real.sqrt (min a b)*Z^(v/2)) := by ring
      _ ≤ Real.sqrt D*K*(Z^(1/4 : ℝ)*Z^(v/2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sqrt_min_le_rpow ha hb) (Real.rpow_nonneg hZ _)) (by positivity)
      _ = _ := by
        have hPos : 0 < v := by dsimp [v]; positivity
        rw [← Real.rpow_add' hZ (by linarith : (1/4 : ℝ)+v/2 ≠ 0)]
        congr 2
        dsimp [v,w]
        ring
  have hUpper : 0 ≤ Real.sqrt D*K*Z^w := by positivity
  have hComb := mul_le_mul
    (Real.rpow_le_rpow hs h1 hτ₁.le) (Real.rpow_le_rpow hs hTest hτ.le)
    (Real.rpow_nonneg hs _) (Real.rpow_nonneg hUpper _)
  rw [← Real.rpow_add' hs (by linarith : 1-τ+τ ≠ 0),
    show 1-τ+τ = 1 by ring,Real.rpow_one] at hComb
  rw [Real.mul_rpow (by positivity : 0 ≤ Real.sqrt D*K) (Real.rpow_nonneg hZ _),
    Real.mul_rpow (Real.sqrt_nonneg _) hK,← Real.rpow_mul hZ] at hComb
  have he : w*(1-τ) = 1/2+1/(4*p) := by dsimp [w,τ]; field_simp; ring
  rw [he] at hComb
  exact hComb.trans_eq (by ring)

theorem restrictedResidual {G X Y : Type*} (S : Finset G) (rowX : G → X) (rowY : G → Y)
    (μ : G → ℝ) (hμ : ∀ g ∈ S, 0 ≤ μ g) (ρX : X → ℝ) (ρY : Y → ℝ)
    (E : Finset X) (F : Finset Y) (R : G → ℂ) (f : X → ℂ) (g : Y → ℂ)
    {p K δ D : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hX : ∀ x ∈ E, 0 ≤ ρX x) (hY : ∀ y ∈ F, 0 ≤ ρY y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hfE : ∀ x ∉ E, f x = 0) (hgF : ∀ y ∉ F, g y = 0)
    (hFiberX : ∀ x ∈ E, ∑ e ∈ S.filter (fun e => rowX e = x), μ e*‖R e‖^2 ≤ K^2*ρX x)
    (hFiberY : ∀ y ∈ F, ∑ e ∈ S.filter (fun e => rowY e = y), μ e*‖R e‖^2 ≤ K^2*ρY y)
    (hTest : ‖∑ e ∈ S, (μ e : ℂ)*R e*star (f (rowX e))*g (rowY e)‖ ≤ δ)
    (hRectangle : (∑ e ∈ S.filter (fun e => rowX e ∈ E ∧ rowY e ∈ F), μ e) ≤
      D*((∑ x ∈ E, ρX x)*(∑ y ∈ F, ρY y))^(1/2+1/p)) :
    let τ : ℝ := 1/(2*(p+1))
    ‖∑ e ∈ S, (μ e : ℂ)*R e*star (f (rowX e))*g (rowY e)‖ ≤
      (Real.sqrt D)^(1-τ)*K^(1-τ)*δ^τ*((∑ x ∈ E, ρX x)*(∑ y ∈ F, ρY y))^(1/2+1/(4*p)) := by
  let T := S.filter fun e => rowX e ∈ E ∧ rowY e ∈ F
  let U (e : G) := (μ e : ℂ)*R e*star (f (rowX e))*g (rowY e)
  let W (e : G) := μ e*‖R e‖^2
  have hSub : T ⊆ S := filter_subset _ _
  have hW : ∀ e ∈ S, 0 ≤ W e := fun e he => mul_nonneg (hμ e he) (sq_nonneg _)
  have hXT : ∀ e ∈ T, rowX e ∈ E := fun e he => (mem_filter.mp he).2.1
  have hYT : ∀ e ∈ T, rowY e ∈ F := fun e he => (mem_filter.mp he).2.2
  have hsum : ∑ e ∈ T, U e = ∑ e ∈ S, U e := by
    apply sum_subset hSub
    intro e he hne
    by_cases h : rowX e ∈ E
    · have h' : rowY e ∉ F := fun h' => hne (mem_filter.mpr ⟨he,h,h'⟩)
      simp [U,hgF _ h']
    · simp [U,hfE _ h]
  have hc : ‖∑ e ∈ S, U e‖ ≤ Real.sqrt (∑ e ∈ T, W e)*Real.sqrt (∑ e ∈ T, μ e) := by
    rw [← hsum,mul_comm]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun e he => ?_).trans
      (finite_weighted_cauchy T μ (fun e => ‖R e‖) (fun e he => hμ e (hSub he))
        (fun _ _ => norm_nonneg _)))
    simp only [U,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hμ e (hSub he)),norm_star]
    have h₀ := mul_nonneg (hμ e (hSub he)) (norm_nonneg (R e))
    have h₁ := mul_nonneg h₀ (norm_nonneg (f (rowX e)))
    exact (mul_le_mul_of_nonneg_left (hg _) h₁).trans
      (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left (hf _) h₀).trans_eq (mul_one _))
  have hFibre : (∑ e ∈ T, W e) ≤ K^2*min (∑ x ∈ E, ρX x) (∑ y ∈ F, ρY y) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg K)]
    exact le_min (sum_fiber_sq_on_rectangle S T hSub rowX E hXT W hW ρX K hFiberX)
      (sum_fiber_sq_on_rectangle S T hSub rowY F hYT W hW ρY K hFiberY)
  exact restricted_residual_scalar hp hK hδ hD (sum_nonneg hX) (sum_nonneg hY)
    (norm_nonneg _) (sum_nonneg fun e he => hW e (hSub he))
    (sum_nonneg fun e he => hμ e (hSub he)) hTest hc hFibre hRectangle

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def complexUnitPhase (z : ℂ) : ℂ := z/(‖z‖ : ℂ)

theorem norm_complexUnitPhase_le (z : ℂ) : ‖complexUnitPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,complexUnitPhase]
  · rw [complexUnitPhase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem complexUnitPhase_mul_norm (z : ℂ) : complexUnitPhase z*(‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz,complexUnitPhase]
  · exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)

def lowLayer (z : ℂ) : ℂ := complexUnitPhase z*(min 1 ‖z‖ : ℝ)

def dyadicLayer (n : ℕ) (z : ℂ) : ℂ :=
  complexUnitPhase z*((min ((2 : ℝ)^(n+1)) ‖z‖-min (2^n) ‖z‖)/2^n : ℝ)

theorem norm_lowLayer_le (z : ℂ) : ‖lowLayer z‖ ≤ 1 := by
  rw [lowLayer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (norm_complexUnitPhase_le z)
    (le_min zero_le_one (norm_nonneg _))).trans (by rw [one_mul]; exact min_le_left _ _)

theorem dyadicLayer_zero {n : ℕ} {z : ℂ} (h : ‖z‖ ≤ (2 : ℝ)^n) : dyadicLayer n z = 0 := by
  have h' : ‖z‖ ≤ (2 : ℝ)^(n+1) := h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  simp [dyadicLayer,min_eq_right h,min_eq_right h']

theorem norm_dyadicLayer_le (n : ℕ) (z : ℂ) : ‖dyadicLayer n z‖ ≤ 1 := by
  let L : ℝ := 2^n
  have hL : 0 < L := by dsimp [L]; positivity
  have hstep : (2 : ℝ)^(n+1) = 2*L := by rw [pow_succ,mul_comm]
  let b := min (2*L) ‖z‖-min L ‖z‖
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_min (by linarith) le_rfl)
  have hUpper : b ≤ L := by
    by_cases h : ‖z‖ ≤ L
    · dsimp [b]
      rw [min_eq_right h,min_eq_right (by linarith : ‖z‖ ≤ 2*L)]
      linarith
    · dsimp [b]
      rw [min_eq_left (le_of_not_ge h)]
      linarith [min_le_left (2*L) ‖z‖]
  change ‖complexUnitPhase z*((min _ _-min L ‖z‖)/L : ℝ)‖ ≤ 1
  rw [hstep,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hb hL.le)]
  exact (mul_le_mul_of_nonneg_right (norm_complexUnitPhase_le z) (div_nonneg hb hL.le)).trans
    (by rw [one_mul,div_le_one hL]; exact hUpper)

theorem dyadicLayer_sum (n : ℕ) (z : ℂ) :
    lowLayer z + ∑ j ∈ range n, ((2 : ℝ)^j : ℂ)*dyadicLayer j z =
      complexUnitPhase z*(min ((2 : ℝ)^n) ‖z‖ : ℝ) := by
  induction n with
  | zero => simp [lowLayer]
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih,dyadicLayer]
    push_cast
    field_simp
    <;> ring

theorem dyadicLayer_decompose {Z : Type*} [Fintype Z] (f : Z → ℂ) :
    ∃ n : ℕ, ∀ x, f x = lowLayer (f x) + ∑ j ∈ range n, ((2 : ℝ)^j : ℂ)*dyadicLayer j (f x) := by
  have hb : ∀ x : Z, ∃ n : ℕ, ‖f x‖ < (2 : ℝ)^n :=
    fun x => pow_unbounded_of_one_lt _ (by norm_num)
  choose k hk using hb
  refine ⟨univ.sup k,fun x => ?_⟩
  rw [dyadicLayer_sum,min_eq_right,complexUnitPhase_mul_norm]
  exact (hk x).le.trans (pow_le_pow_right₀ (by norm_num) (le_sup (f := k) (mem_univ x)))

theorem dyadic_level_mass {Z : Type*} [Fintype Z] (ρ : Z → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (f : Z → ℂ) (hf : (∑ x, ρ x*‖f x‖^2) ≤ 1) (n : ℕ) :
    (∑ x ∈ univ.filter (fun x => (2 : ℝ)^n < ‖f x‖), ρ x) ≤ ((2 : ℝ)^n)^(-2 : ℤ) := by
  let T := univ.filter (fun x => (2 : ℝ)^n < ‖f x‖)
  let L : ℝ := 2^n
  have hL : 0 < L := by dsimp [L]; positivity
  have h₁ : L^2*(∑ x ∈ T, ρ x) ≤ 1 := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ =>
        mul_nonneg (hρ x) (sq_nonneg _))).trans hf)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL.le (mem_filter.mp hx).2.le 2) (hρ x)
  change (∑ x ∈ T, ρ x) ≤ L^(-2 : ℤ)
  rw [zpow_neg,zpow_ofNat,← one_div,le_div_iff₀ (sq_pos_of_pos hL),mul_comm]
  exact h₁

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

def layerScale {n : ℕ} (j : Option (Fin n)) : ℝ :=
  j.elim 1 (fun i => (2 : ℝ)^i.val)

def layerTest {n : ℕ} (j : Option (Fin n)) (z : ℂ) : ℂ :=
  j.elim (lowLayer z) fun i => dyadicLayer i.val z

def layerSet {X : Type*} [Fintype X] {n : ℕ} (f : X → ℂ) (j : Option (Fin n)) : Finset X :=
  j.elim univ (fun i => univ.filter (fun x => (2 : ℝ)^i.val < ‖f x‖))

theorem layerTest_bounds {X : Type*} [Fintype X] {n : ℕ} (f : X → ℂ) (j : Option (Fin n)) (x : X) :
    ‖layerTest j (f x)‖ ≤ 1 ∧ (x ∉ layerSet f j → layerTest j (f x) = 0) := by
  cases j with
  | none => exact ⟨norm_lowLayer_le _,fun h => False.elim (h (mem_univ _))⟩
  | some i =>
    exact ⟨norm_dyadicLayer_le _ _,fun h => dyadicLayer_zero (by simpa [layerSet,not_lt] using h)⟩

theorem layerTest_fin_decompose {X : Type*} [Fintype X] (f : X → ℂ) :
    ∃ n : ℕ, ∀ x, f x = ∑ j : Option (Fin n), (layerScale j : ℂ)*layerTest j (f x) := by
  obtain ⟨n,hn⟩ := dyadicLayer_decompose f
  refine ⟨n,fun x => ?_⟩
  rw [Fintype.sum_option]
  simp only [layerScale,layerTest,Option.elim_none,Option.elim_some,Complex.ofReal_one,one_mul]
  have hx := hn x
  rw [sum_range (f := fun j => ((2 : ℝ)^j : ℂ)*dyadicLayer j (f x))] at hx
  simpa only [Complex.ofReal_pow] using hx

def layerCost {p U : ℝ} (hp : 0 < p) (hU : 0 ≤ U) : ℝ :=
  U^(1/2+1/(4*p))+(1-(2 : ℝ)^(-(1/(2*p))))⁻¹

theorem layerCost_nonneg {p U : ℝ} (hp : 0 < p) (hU : 0 ≤ U) : 0 ≤ layerCost hp hU := by
  unfold layerCost
  have he : -(1/(2*p)) < 0 := neg_neg_of_pos (div_pos zero_lt_one (by positivity))
  have hh : (2 : ℝ)^(-(1/(2*p))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  exact add_nonneg (Real.rpow_nonneg hU _) (inv_nonneg.mpr (sub_nonneg.mpr hh.le))

theorem sum_layer_cost {X : Type*} [Fintype X] {n : ℕ} (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (f : X → ℂ) (hf : (∑ x, ρ x*‖f x‖^2) ≤ 1) {p U : ℝ}
    (hp : 0 < p) (hU : 0 ≤ U) (hMass : (∑ x, ρ x) ≤ U) :
    (∑ j : Option (Fin n), layerScale j*(∑ x ∈ layerSet f j, ρ x)^(1/2+1/(4*p))) ≤
      layerCost hp hU := by
  let b : ℝ := 1/2+1/(4*p)
  let q : ℝ := 2^(-(1/(2*p)) : ℝ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_neg_of_pos (div_pos zero_lt_one (by positivity)))
  rw [Fintype.sum_option]
  refine add_le_add ?_ ?_
  · simpa only [layerScale,layerSet,Option.elim_none,one_mul] using
      Real.rpow_le_rpow (sum_nonneg fun x _ => hρ x) hMass hb
  · simp only [layerScale,layerSet,Option.elim_some]
    calc
      _ ≤ ∑ j : Fin n, q^j.val := by
        apply sum_le_sum
        intro j _
        let T := univ.filter (fun x => (2 : ℝ)^j.val < ‖f x‖)
        let L : ℝ := 2^j.val
        have hL : 0 < L := by dsimp [L]; positivity
        have hs := Real.rpow_le_rpow (sum_nonneg fun x _ => hρ x) (dyadic_level_mass ρ hρ f hf j.val) hb
        refine (mul_le_mul_of_nonneg_left hs hL.le).trans_eq ?_
        change L*(L^(-2 : ℤ))^b = q^j.val
        rw [← Real.rpow_intCast,← Real.rpow_mul hL.le]
        push_cast
        calc
          L*L^(-2*b) = L^(1+(-2)*b) := by rw [Real.rpow_add hL,Real.rpow_one]
          _ = L^(-(1/(2*p))) := by rw [show (1 : ℝ)+(-2)*b = -(1/(2*p)) by dsimp [b]; ring]
          _ = q^j.val := by
            dsimp [L,q]
            simp only [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
      _ ≤ (1-q)⁻¹ := by
        rw [← sum_range (f := fun j => q^j),← one_div,le_div_iff₀ (sub_pos.mpr hq₁),mul_comm]
        have hGeom : (1-q)*(∑ j ∈ range n, q^j) = 1-q^n := by
          induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring
        rw [hGeom]
        linarith [pow_nonneg hq₀ n]

def residualPair {G X Y : Type*} (S : Finset G) (rowX : G → X) (rowY : G → Y)
    (μ : G → ℝ) (R : G → ℂ) (f : X → ℂ) (g : Y → ℂ) : ℂ :=
  ∑ e ∈ S, (μ e : ℂ)*R e*star (f (rowX e))*g (rowY e)

theorem norm_residual_pair_of_restricted {G X Y : Type*} [Fintype X] [Fintype Y]
    (S : Finset G) (rowX : G → X) (rowY : G → Y) (μ : G → ℝ) (R : G → ℂ)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hX : ∀ x, 0 ≤ ρX x) (hY : ∀ y, 0 ≤ ρY y)
    {p U V C : ℝ} (hp : 0 < p) (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hMassX : (∑ x, ρX x) ≤ U) (hMassY : (∑ y, ρY y) ≤ V)
    (hRestricted : ∀ (f : X → ℂ) (g : Y → ℂ) (E : Finset X) (F : Finset Y),
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      (∀ x ∉ E, f x = 0) → (∀ y ∉ F, g y = 0) →
      ‖residualPair S rowX rowY μ R f g‖ ≤
        C*((∑ x ∈ E, ρX x)*(∑ y ∈ F, ρY y))^(1/2+1/(4*p)))
    (f : X → ℂ) (g : Y → ℂ)
    (hf : (∑ x, ρX x*‖f x‖^2) ≤ 1) (hg : (∑ y, ρY y*‖g y‖^2) ≤ 1) :
    ‖residualPair S rowX rowY μ R f g‖ ≤ C*layerCost hp hU*layerCost hp hV := by
  obtain ⟨n,hn⟩ := layerTest_fin_decompose f
  obtain ⟨m,hm⟩ := layerTest_fin_decompose g
  let I := Option (Fin n)
  let J := Option (Fin m)
  let a (i : I) := layerScale i
  let b (j : J) := layerScale j
  let F (i : I) (x : X) := layerTest i (f x)
  let G' (j : J) (y : Y) := layerTest j (g y)
  have ha (i : I) : 0 ≤ a i := by cases i <;> simp [a,layerScale] <;> positivity
  have hb (j : J) : 0 ≤ b j := by cases j <;> simp [b,layerScale] <;> positivity
  have hPoint (e : G) :
      (μ e : ℂ)*R e*star (f (rowX e))*g (rowY e) =
      ∑ i : I, ∑ j : J, (a i*b j : ℝ)*((μ e : ℂ)*R e*star (F i (rowX e))*G' j (rowY e)) := by
    rw [hn (rowX e),hm (rowY e),star_sum]
    simp_rw [mul_sum,sum_mul]
    rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change (μ e : ℂ)*R e*star ((a i : ℂ)*F i (rowX e))*((b j : ℂ)*G' j (rowY e)) = _
    rw [star_mul]
    simp only [Complex.ofReal_mul,← starRingEnd_apply,Complex.conj_ofReal]
    ring
  have hExpand : residualPair S rowX rowY μ R f g =
      ∑ i : I, ∑ j : J, (a i*b j : ℝ)*residualPair S rowX rowY μ R (F i) (G' j) := by
    unfold residualPair
    simp_rw [hPoint,mul_sum]
    rw [sum_comm (s := S) (t := (univ : Finset I))]
    exact sum_congr rfl fun i _ => sum_comm
  let θ : ℝ := 1/2+1/(4*p)
  let A (i : I) := (∑ x ∈ layerSet f i, ρX x)^θ
  let B (j : J) := (∑ y ∈ layerSet g j, ρY y)^θ
  have hA (i : I) : 0 ≤ A i := Real.rpow_nonneg (sum_nonneg fun x _ => hX x) _
  have hB (j : J) : 0 ≤ B j := Real.rpow_nonneg (sum_nonneg fun y _ => hY y) _
  rw [hExpand]
  calc
    _ ≤ ∑ i : I, ∑ j : J, a i*b j*(C*(A i*B j)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      have h := hRestricted (F i) (G' j) (layerSet f i) (layerSet g j)
        (fun x => (layerTest_bounds f i x).1) (fun y => (layerTest_bounds g j y).1)
        (fun x => (layerTest_bounds f i x).2) (fun y => (layerTest_bounds g j y).2)
      rw [Real.mul_rpow (sum_nonneg fun x _ => hX x) (sum_nonneg fun y _ => hY y)] at h
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (ha i) (hb j))]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (ha i) (hb j))
    _ = C*(∑ i : I, a i*A i)*(∑ j : J, b j*B j) := by
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      have hCostX : (∑ i : I, a i*A i) ≤ layerCost hp hU := sum_layer_cost ρX hX f hf hp hU hMassX
      have hCostY : (∑ j : J, b j*B j) ≤ layerCost hp hV := sum_layer_cost ρY hY g hg hp hV hMassY
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCostX hC) hCostY
        (sum_nonneg fun j _ => mul_nonneg (hb j) (hB j)) (mul_nonneg hC (layerCost_nonneg hp hU))

theorem opNorm_of_unit_pairs {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] (A : E →L[ℂ] F) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ f g, ‖f‖ = 1 → ‖g‖ = 1 → ‖inner ℂ f (A g)‖ ≤ C) :
    ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro g hg
  by_cases hz : A g = 0
  · simpa [hz] using hC
  let a := ‖A g‖
  have ha : 0 < a := norm_pos_iff.mpr hz
  let f := ((a⁻¹ : ℝ) : ℂ) • A g
  have hf : ‖f‖ = 1 := by
    dsimp only [f]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have he : inner ℂ f (A g) = (a : ℂ) := by
    dsimp only [f]
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
    change ((a⁻¹ : ℝ) : ℂ)*(a : ℂ)^2 = (a : ℂ)
    rw [Complex.ofReal_inv,pow_two,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast ha.ne'),one_mul]
  simpa [he,Real.norm_of_nonneg ha.le] using h f g hf hg

def unweightVector {Z : Type*} (ρ : Z → ℝ) (f : EuclideanSpace ℂ Z) (x : Z) : ℂ :=
  f x/(Real.sqrt (ρ x) : ℂ)

theorem unweightVector_l2 {Z : Type*} [Fintype Z] (ρ : Z → ℝ) (hρ : ∀ x, 0 < ρ x)
    (f : EuclideanSpace ℂ Z) : (∑ x, ρ x*‖unweightVector ρ f x‖^2) = ‖f‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg _)]
  refine sum_congr rfl fun x _ => ?_
  rw [unweightVector,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (hρ x).le,← mul_div_assoc,mul_comm (ρ x),mul_div_cancel_right₀ _ (hρ x).ne']

theorem residualNorm {G X Y : Type*} [Fintype X] [Fintype Y]
    (S : Finset G) (rowX : G → X) (rowY : G → Y) (μ : G → ℝ) (R : G → ℂ)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hX : ∀ x, 0 < ρX x) (hY : ∀ y, 0 < ρY y)
    (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    (hPair : ∀ f g, inner ℂ f (A g) =
      residualPair S rowX rowY μ R (unweightVector ρX f) (unweightVector ρY g))
    {p U V C : ℝ} (hp : 0 < p) (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hMassX : (∑ x, ρX x) ≤ U) (hMassY : (∑ y, ρY y) ≤ V)
    (hRestricted : ∀ (f : X → ℂ) (g : Y → ℂ) (E : Finset X) (F : Finset Y),
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      (∀ x ∉ E, f x = 0) → (∀ y ∉ F, g y = 0) →
      ‖residualPair S rowX rowY μ R f g‖ ≤
        C*((∑ x ∈ E, ρX x)*(∑ y ∈ F, ρY y))^(1/2+1/(4*p))) :
    ‖A‖ ≤ C*layerCost hp hU*layerCost hp hV := by
  apply opNorm_of_unit_pairs A (mul_nonneg (mul_nonneg hC (layerCost_nonneg hp hU))
    (layerCost_nonneg hp hV))
  intro f g hf hg
  rw [hPair]
  apply norm_residual_pair_of_restricted S rowX rowY μ R ρX ρY
    (fun x => (hX x).le) (fun y => (hY y).le) hp hU hV hC hMassX hMassY hRestricted
  · rw [unweightVector_l2 ρX hX,hf,one_pow]
  · rw [unweightVector_l2 ρY hY,hg,one_pow]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem weightedIncidence_pair (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (hX : Function.Injective rowX) (hY : Function.Injective rowY)
    (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y)
    (hx : ∀ e ∈ S, rowX (ix e) = M.incidenceRowX e)
    (hy : ∀ e ∈ S, rowY (iy e) = M.incidenceRowY e)
    (R : M.Point ℤ → ℂ) {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℂ X) (g : EuclideanSpace ℂ Y) :
    let ν := (t^M.rowDimension)⁻¹
    let μ := (t^M.homogeneousDimension)⁻¹
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S R t (rowX x) (rowY y)
    inner ℂ f (H.toEuclideanLin g) =
      residualPair S ix iy (fun _ => μ) R (unweightVector (fun _ => ν) f) (unweightVector (fun _ => ν) g) := by
  intro ν μ H
  let a : ℂ := (Real.sqrt ν : ℂ)⁻¹
  have ha : star a = a := by simp [a,← starRingEnd_apply]
  have hEntry (x : X) (y : Y) :
      H x y = ∑ e ∈ S, (μ : ℂ)*R e*(if ix e = x then a else 0)*(if iy e = y then a else 0) := by
    rw [show H x y = M.incidenceEntry S R t (rowX x) (rowY y) by rfl,M.incidenceEntry_normalized S R ht]
    refine sum_congr rfl fun e he => ?_
    by_cases heX : ix e = x <;> by_cases heY : iy e = y <;>
      simp [← hx e he,← hy e he,hX.eq_iff,hY.eq_iff,heX,heY,μ,a,ν]
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  change (∑ x, star (f x)*(∑ y, H x y*g y)) = _
  have hExpansion : (∑ x, star (f x)*(∑ y, H x y*g y)) =
      ∑ x, ∑ y, ∑ e ∈ S, star (f x) *
        ((μ : ℂ)*R e*(if ix e = x then a else 0)*(if iy e = y then a else 0)*g y) := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hEntry,sum_mul,mul_sum]
  rw [hExpansion]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := S)]
  rw [sum_comm (s := (univ : Finset X)) (t := S)]
  apply sum_congr rfl
  intro e he
  rw [sum_eq_single (ix e)]
  · rw [sum_eq_single (iy e)]
    · simp only [ite_true,unweightVector,div_eq_mul_inv,star_mul]
      have ha' : star ((Real.sqrt ν : ℂ)⁻¹) = a := ha
      rw [ha']
      change star (f (ix e))*((μ : ℂ)*R e*a*a*g (iy e)) =
        (μ : ℂ)*R e*(a*star (f (ix e)))*(g (iy e)*a)
      ring
    · intro y _ hne
      simp [Ne.symm hne]
    · simp
  · intro x _ hne
    exact sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · simp

set_option maxHeartbeats 850000 in
theorem incidenceResidualNorm (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (hX : Function.Injective rowX) (hY : Function.Injective rowY)
    (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y)
    (hx : ∀ e ∈ S, rowX (ix e) = M.incidenceRowX e)
    (hy : ∀ e ∈ S, rowY (iy e) = M.incidenceRowY e)
    (R : M.Point ℤ → ℂ) {t p K δ D U V : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    let ν := (t^M.rowDimension)⁻¹
    let μ := (t^M.homogeneousDimension)⁻¹
    (ν*Fintype.card X ≤ U) → (ν*Fintype.card Y ≤ V) →
    (∀ x, ∑ e ∈ S.filter (fun e => ix e = x), μ*‖R e‖^2 ≤ K^2*ν) →
    (∀ y, ∑ e ∈ S.filter (fun e => iy e = y), μ*‖R e‖^2 ≤ K^2*ν) →
    (∀ (f : X → ℂ) (g : Y → ℂ), (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
       ‖residualPair S ix iy (fun _ => μ) R f g‖ ≤ δ) →
    (∀ (E : Finset X) (F : Finset Y), (∑ e ∈ S.filter (fun e => ix e ∈ E ∧ iy e ∈ F), μ) ≤
      D*((ν*E.card)*(ν*F.card))^(1/2+1/p)) →
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S R t (rowX x) (rowY y)
    let τ : ℝ := 1/(2*(p+1))
    ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤
      ((Real.sqrt D)^(1-τ)*K^(1-τ)*δ^τ)*layerCost hp hU*layerCost hp hV := by
  intro ν μ hMassX hMassY hFiberX hFiberY hTest hRect H τ
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  let C := (Real.sqrt D)^(1-τ)*K^(1-τ)*δ^τ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPair := M.weightedIncidence_pair S rowX rowY hX hY ix iy hx hy R ht
  refine residualNorm S ix iy (fun _ => μ) R (fun _ => ν) (fun _ => ν)
    (fun _ => hν) (fun _ => hν) H.toEuclideanLin.toContinuousLinearMap hPair hp hU hV hC
    (by simpa [sum_const,nsmul_eq_mul,mul_comm] using hMassX)
    (by simpa [sum_const,nsmul_eq_mul,mul_comm] using hMassY) ?_
  intro f g E F hf hg hfE hgF
  refine restrictedResidual S ix iy (fun _ => μ) (fun _ _ => hμ) (fun _ => ν) (fun _ => ν)
    E F R f g hp hK hδ hD (fun _ _ => hν.le) (fun _ _ => hν.le) hf hg hfE hgF
    (fun x _ => hFiberX x) (fun y _ => hFiberY y) (hTest f g hf hg) ?_
  simpa [sum_const,nsmul_eq_mul,mul_comm] using hRect E F

end NilpotentActions.GradedModel
end
