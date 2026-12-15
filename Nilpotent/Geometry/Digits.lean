module

public import Nilpotent.Geometry.Gauge

/-!
# Digits
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def digitBase (i : M.Index) : ℤ := (2 : ℤ)^M.weight i

theorem digitBase_pos (i : M.Index) : 0 < M.digitBase i := by
  unfold digitBase
  positivity

def Digit := {e : M.Point ℤ // ∀ i, 0 ≤ e.coord i ∧ e.coord i < M.digitBase i}

def digitCorrection (i : M.Index) (e m : M.Index → ℤ) : ℤ :=
  (M.correction i).eval₂ (Int.castRingHom ℤ) (Sum.elim e (fun j => M.digitBase j*m j))

theorem digitCorrection_congr_below (i : M.Index) {e e' m m' : M.Index → ℤ}
    (he : ∀ j, M.weight j < M.weight i → e j = e' j)
    (hm : ∀ j, M.weight j < M.weight i → m j = m' j) :
    M.digitCorrection i e m = M.digitCorrection i e' m' := by
  unfold digitCorrection
  apply M.correction_eval_congr_below
  intro j hj
  cases j with
  | inl j => exact he j hj
  | inr j => exact congrArg (M.digitBase j * ·) (hm j hj)

theorem digitWeightOrder : WellFounded (fun i j : M.Index => M.weight i < M.weight j) :=
  (measure M.weight).wf

def digitStage (g : M.Point ℤ) (i : M.Index)
    (lower : ∀ j : M.Index, M.weight j < M.weight i → ℤ × ℤ) : ℤ × ℤ := by
  classical
  let e (j : M.Index) := if h : M.weight j < M.weight i then (lower j h).1 else 0
  let m (j : M.Index) := if h : M.weight j < M.weight i then (lower j h).2 else 0
  let r := g.coord i-M.digitCorrection i e m
  exact (r % M.digitBase i,r / M.digitBase i)

def digitParts (g : M.Point ℤ) : M.Index → ℤ × ℤ :=
  (M.digitWeightOrder).fix (M.digitStage g)

theorem digitParts_apply (g : M.Point ℤ) (i : M.Index) :
    let r := g.coord i-M.digitCorrection i (fun j => (M.digitParts g j).1) (fun j => (M.digitParts g j).2)
    M.digitParts g i = (r % M.digitBase i,r / M.digitBase i) := by
  classical
  dsimp only
  conv_lhs =>
    unfold digitParts
    rw [WellFounded.fix_eq]
  unfold digitStage
  change (_,_) = (_,_)
  have hcorr := M.digitCorrection_congr_below i
    (e := fun j => if M.weight j < M.weight i then (M.digitParts g j).1 else 0)
    (m := fun j => if M.weight j < M.weight i then (M.digitParts g j).2 else 0)
    (e' := fun j => (M.digitParts g j).1) (m' := fun j => (M.digitParts g j).2)
    (fun j hj => if_pos hj) (fun j hj => if_pos hj)
  rw [← hcorr]
  rfl

def digitRemainder (g : M.Point ℤ) : M.Digit :=
  ⟨⟨fun i => (M.digitParts g i).1⟩,fun i => by
    change 0 ≤ (M.digitParts g i).1 ∧ (M.digitParts g i).1 < M.digitBase i
    rw [M.digitParts_apply]
    exact ⟨Int.emod_nonneg _ (M.digitBase_pos i).ne',Int.emod_lt_of_pos _ (M.digitBase_pos i)⟩⟩

def digitQuotient (g : M.Point ℤ) : M.Point ℤ := ⟨fun i => (M.digitParts g i).2⟩

def digitJoin (e : M.Digit) (m : M.Point ℤ) : M.Point ℤ := M.product e.val (M.dilate 2 m)

theorem digitJoin_coord (e : M.Digit) (m : M.Point ℤ) (i : M.Index) :
    (M.digitJoin e m).coord i = e.val.coord i+M.digitBase i*m.coord i+
      M.digitCorrection i e.val.coord m.coord := rfl

theorem digitJoin_parts (g : M.Point ℤ) : M.digitJoin (M.digitRemainder g) (M.digitQuotient g) = g := by
  apply Point.ext
  funext i
  rw [M.digitJoin_coord]
  let c := M.digitCorrection i (fun j => (M.digitParts g j).1) (fun j => (M.digitParts g j).2)
  change (M.digitParts g i).1+M.digitBase i*(M.digitParts g i).2+c = g.coord i
  rw [M.digitParts_apply]
  change (g.coord i-c)%M.digitBase i+M.digitBase i*((g.coord i-c)/M.digitBase i)+c = g.coord i
  rw [mul_comm (M.digitBase i),Int.emod_add_ediv_mul]
  abel

theorem digitParts_join (e : M.Digit) (m : M.Point ℤ) (i : M.Index) :
    M.digitParts (M.digitJoin e m) i = (e.val.coord i,m.coord i) := by
  induction i using (M.digitWeightOrder).induction with
  | h i ih =>
    have hcorr := M.digitCorrection_congr_below i
      (fun j hj => congrArg Prod.fst (ih j hj)) (fun j hj => congrArg Prod.snd (ih j hj))
    rw [M.digitParts_apply,hcorr,M.digitJoin_coord,add_sub_cancel_right]
    have he := e.property i
    have hbase := M.digitBase_pos i
    rw [mul_comm (M.digitBase i),Int.add_mul_emod_self_right,Int.emod_eq_of_lt he.1 he.2,
      Int.add_mul_ediv_right _ _ hbase.ne',Int.ediv_eq_zero_of_lt he.1 he.2,zero_add]

def divideDigit : M.Digit × M.Point ℤ ≃ M.Point ℤ where
  toFun p := M.digitJoin p.1 p.2
  invFun g := (M.digitRemainder g,M.digitQuotient g)
  left_inv := by
    rintro ⟨e,m⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Point.ext
      funext i
      exact congrArg Prod.fst (M.digitParts_join e m i)
    · apply Point.ext
      funext i
      exact congrArg Prod.snd (M.digitParts_join e m i)
  right_inv := M.digitJoin_parts

def digitFinEquiv : M.Digit ≃ (∀ i : M.Index, Fin (2^M.weight i)) where
  toFun e i := ⟨(e.val.coord i).toNat,by
    have he := e.property i
    have h : (e.val.coord i).toNat < 2^M.weight i := by
      have h' : ((e.val.coord i).toNat : ℤ) < (2 : ℤ)^M.weight i := by
        rw [Int.toNat_of_nonneg he.1]
        exact he.2
      exact_mod_cast h'
    exact h⟩
  invFun r := ⟨⟨fun i => ((r i : ℕ) : ℤ)⟩,fun i => by
    have h := (r i).isLt
    change 0 ≤ ((r i : ℕ) : ℤ) ∧ ((r i : ℕ) : ℤ) < (2 : ℤ)^M.weight i
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast h⟩⟩
  left_inv e := by
    apply Subtype.ext
    apply Point.ext
    funext i
    exact Int.toNat_of_nonneg (e.property i).1
  right_inv r := by
    funext i
    apply Fin.ext
    exact Int.toNat_natCast _

instance : Fintype M.Digit := by
  classical
  letI := M.finiteIndex
  exact Fintype.ofEquiv _ M.digitFinEquiv.symm

theorem card_digit : Fintype.card M.Digit = 2^M.homogeneousDimension := by
  classical
  letI := M.finiteIndex
  rw [Fintype.card_congr M.digitFinEquiv,Fintype.card_pi]
  simp only [Fintype.card_fin,homogeneousDimension]
  exact Finset.prod_pow_eq_pow_sum _ _ _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Filter
open scoped Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def digitReal (e : M.Digit) : M.Point ℝ := M.coeffMap (Int.castRingHom ℝ) e.val

theorem gauge_digitReal (e : M.Digit) : M.gauge (M.digitReal e) ≤ 2 := by
  apply (M.gauge_le_iff _ (by norm_num)).mpr
  intro i
  obtain ⟨h₀, h₁⟩ := e.property i
  change |(e.val.coord i : ℝ)| ≤ (2 : ℝ)^M.weight i
  rw [abs_of_nonneg (by exact_mod_cast h₀)]
  unfold digitBase at h₁
  exact_mod_cast h₁.le

def digitIncrement (e : ℕ → M.Digit) (n : ℕ) : M.Point ℝ :=
  M.dilate ((1/2 : ℝ)^(n+1)) (M.digitReal (e n))

theorem gauge_digitIncrement (e : ℕ → M.Digit) (n : ℕ) :
    M.gauge (M.digitIncrement e n) ≤ (1/2 : ℝ)^n := by
  rw [digitIncrement,M.gauge_dilate (by positivity)]
  exact (mul_le_mul_of_nonneg_left (M.gauge_digitReal (e n)) (by positivity)).trans_eq (by
    rw [pow_succ]
    ring)

def digitPrefixList (e : ℕ → M.Digit) : ℕ → List (M.Point ℝ)
  | 0 => []
  | n+1 => M.digitIncrement e n :: digitPrefixList e n

def digitPrefix (e : ℕ → M.Digit) (n : ℕ) : M.Point ℝ := (M.digitPrefixList e n).prod

theorem digitPrefix_zero (e : ℕ → M.Digit) : M.digitPrefix e 0 = 1 := rfl

theorem digitPrefix_succ (e : ℕ → M.Digit) (n : ℕ) :
    M.digitPrefix e (n+1) = M.digitIncrement e n*M.digitPrefix e n := rfl

theorem gaugeSum_digitPrefixList (e : ℕ → M.Digit) (n : ℕ) :
    M.gaugeSum (M.digitPrefixList e n) ≤ 2*(1-(1/2 : ℝ)^n) := by
  induction n with
  | zero => norm_num [digitPrefixList,gaugeSum]
  | succ n ih =>
    change M.gaugeSum (M.digitIncrement e n :: M.digitPrefixList e n) ≤ _
    rw [M.gaugeSum_cons]
    calc
      _ ≤ (1/2 : ℝ)^n+2*(1-(1/2 : ℝ)^n) := add_le_add (M.gauge_digitIncrement e n) ih
      _ = _ := by rw [pow_succ]; ring

theorem digitPrefix_uniformGauge :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (e : ℕ → M.Digit) (n : ℕ), M.gauge (M.digitPrefix e n) ≤ C := by
  obtain ⟨A,hA,hprod⟩ := M.gauge_product_sum
  refine ⟨2*A,by linarith,fun e n => ?_⟩
  apply (hprod (M.digitPrefixList e n)).trans
  have h := M.gaugeSum_digitPrefixList e n
  have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
  linarith [mul_le_mul_of_nonneg_left (show M.gaugeSum (M.digitPrefixList e n) ≤ 2 by linarith)
    (zero_le_one.trans hA)]

theorem digitPrefix_uniformStep :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ → M.Digit) (i : M.Index) (n : ℕ),
      dist ((M.digitPrefix e n).coord i) ((M.digitPrefix e (n+1)).coord i) ≤ C/2/2^n := by
  classical
  letI := M.finiteIndex
  obtain ⟨A,hA,hGauge⟩ := M.digitPrefix_uniformGauge
  let K := A^d
  have hK : 1 ≤ K := one_le_pow₀ hA
  let C := 1+∑ i : M.Index, M.prefixCorrectionCost K i
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (sum_nonneg fun i _ => M.prefixCorrectionCost_nonneg (zero_le_one.trans hK) i)
  refine ⟨2*C,by linarith,fun e i n => ?_⟩
  let a := M.digitIncrement e n
  let g := M.digitPrefix e n
  let r := (1/2 : ℝ)^n
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha (j : M.Index) : |a.coord j| ≤ r :=
    ((M.gauge_le_iff _ hr).mp (M.gauge_digitIncrement e n) j).trans
      ((pow_le_pow_of_le_one hr hr₁ (M.positive j)).trans_eq (pow_one _))
  have hg (j : M.Index) : |g.coord j| ≤ K :=
    ((M.gauge_le_iff _ (zero_le_one.trans hA)).mp (hGauge e n) j).trans
      (pow_le_pow_right₀ hA (M.bound j))
  have hcorr := M.correction_bound_small_left i hr hr₁ hK ha (fun j _ => hg j)
  have hcost : 1+M.prefixCorrectionCost K i ≤ C := add_le_add le_rfl
    (single_le_sum (f := M.prefixCorrectionCost K)
      (fun j _ => M.prefixCorrectionCost_nonneg (zero_le_one.trans hK) j) (mem_univ i))
  rw [dist_comm,Real.dist_eq,M.digitPrefix_succ]
  change |a.coord i+g.coord i+
    (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord g.coord)-g.coord i| ≤ _
  rw [show a.coord i+g.coord i+
      (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord g.coord)-g.coord i =
      a.coord i+(M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord g.coord) by ring]
  calc
    _ ≤ r+M.prefixCorrectionCost K i*r := (abs_add_le _ _).trans (add_le_add (ha i) hcorr)
    _ = (1+M.prefixCorrectionCost K i)*r := by ring
    _ ≤ C*r := mul_le_mul_of_nonneg_right hcost hr
    _ = _ := by dsimp [r]; rw [div_pow,one_pow,div_eq_mul_inv]; ring

theorem digitCoordinates_converge (e : ℕ → M.Digit) (i : M.Index) :
    ∃ y : ℝ, Tendsto (fun n => (M.digitPrefix e n).coord i) atTop (𝓝 y) := by
  obtain ⟨C,_,hC⟩ := M.digitPrefix_uniformStep
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hC e i))

def digitLimit (e : ℕ → M.Digit) : M.Point ℝ :=
  ⟨fun i => Classical.choose (M.digitCoordinates_converge e i)⟩

theorem tendsto_digitPrefix (e : ℕ → M.Digit) (i : M.Index) :
    Tendsto (fun n => (M.digitPrefix e n).coord i) atTop (𝓝 ((M.digitLimit e).coord i)) :=
  Classical.choose_spec (M.digitCoordinates_converge e i)

theorem digitLimit_uniformTail :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ → M.Digit) (i : M.Index) (n : ℕ),
      dist ((M.digitPrefix e n).coord i) ((M.digitLimit e).coord i) ≤ C/2^n := by
  obtain ⟨C,hC,hStep⟩ := M.digitPrefix_uniformStep
  exact ⟨C,hC,fun e i n => dist_le_of_le_geometric_two_of_tendsto
    (hStep e i) (M.tendsto_digitPrefix e i) n⟩

theorem digitPrefix_congr (e f : ℕ → M.Digit) (n : ℕ) (h : ∀ k < n, e k = f k) :
    M.digitPrefix e n = M.digitPrefix f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [M.digitPrefix_succ,M.digitPrefix_succ,ih (fun k hk => h k (by omega))]
    simp [digitIncrement,h n (by omega)]

theorem digitLimit_prefix_distance :
    ∃ C : ℝ, 0 < C ∧ ∀ (e f : ℕ → M.Digit) (n : ℕ),
      (∀ k < n, e k = f k) → ∀ i, dist ((M.digitLimit e).coord i) ((M.digitLimit f).coord i) ≤ C/2^n := by
  obtain ⟨C,hC,hTail⟩ := M.digitLimit_uniformTail
  refine ⟨2*C,by positivity,fun e f n he i => ?_⟩
  have hprefix := M.digitPrefix_congr e f n he
  have ha := hTail e i n
  have hb := hTail f i n
  rw [dist_comm,hprefix] at ha
  exact ((dist_triangle _ ((M.digitPrefix f n).coord i) _).trans (add_le_add ha hb)).trans_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

def baseDigitPrefix {b : ℕ} (a : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*baseDigitPrefix a n+(a n : ℕ)

theorem baseDigitPrefix_eq_sum {b : ℕ} [NeZero b] (a : ℕ → Fin b) (n : ℕ) :
    (baseDigitPrefix a n : ℝ) = (b : ℝ)^n*∑ k ∈ range n, Real.ofDigitsTerm a k := by
  induction n with
  | zero => simp [baseDigitPrefix]
  | succ n ih =>
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    have hpow : ((b : ℝ)^(n+1)) ≠ 0 := pow_ne_zero _ hb
    rw [baseDigitPrefix,Nat.cast_add,Nat.cast_mul,ih,sum_range_succ,mul_add]
    have hlast : (b : ℝ)^(n+1)*Real.ofDigitsTerm a n = ((a n : ℕ) : ℝ) := by
      unfold Real.ofDigitsTerm
      rw [mul_left_comm,mul_inv_cancel₀ hpow,mul_one]
    rw [hlast,pow_succ',mul_assoc]

def CanonicalBaseDigits {b : ℕ} (a : ℕ → Fin b) : Prop :=
  ∀ n, Real.ofDigits (fun k => a (k+n)) < 1

theorem ofDigits_lt_one_iff {b : ℕ} (hb : 1 < b) (a : ℕ → Fin b) :
    Real.ofDigits a < 1 ↔ ∃ j, (a j : ℕ) < b-1 := by
  let aMax : ℕ → Fin b := fun _ => ⟨b-1,Nat.sub_one_lt_of_lt hb⟩
  constructor
  · intro h
    by_contra! he
    have hEq : a = aMax := by
      funext j
      apply Fin.ext
      change (a j : ℕ) = b-1
      exact le_antisymm (by have := (a j).isLt; omega) (he j)
    rw [hEq] at h
    exact lt_irrefl (1 : ℝ) ((Real.ofDigits_const_last_eq_one' hb) ▸ h)
  · rintro ⟨j,hj⟩
    have hle (k : ℕ) : Real.ofDigitsTerm a k ≤ Real.ofDigitsTerm aMax k := by
      exact Real.ofDigitsTerm_le
        |>.trans_eq (by
          have hb' : 1 ≤ b := hb.le
          simp [Real.ofDigitsTerm,aMax,Nat.cast_sub hb'])
    have hlt : Real.ofDigitsTerm a j < Real.ofDigitsTerm aMax j := by
      apply mul_lt_mul_of_pos_right (by exact_mod_cast hj)
      have hbp : (0 : ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb)
      exact inv_pos.mpr (pow_pos hbp _)
    have he := Summable.tsum_lt_tsum hle hlt Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
    exact he.trans_eq (Real.ofDigits_const_last_eq_one' hb)

theorem canonicalBaseDigits_iff {b : ℕ} (hb : 1 < b) (a : ℕ → Fin b) :
    CanonicalBaseDigits a ↔ ∀ n, ∃ j ≥ n, (a j : ℕ) < b-1 := by
  unfold CanonicalBaseDigits
  simp_rw [ofDigits_lt_one_iff hb]
  constructor
  · intro h n
    obtain ⟨k,hk⟩ := h n
    exact ⟨k+n,by omega,hk⟩
  · intro h n
    obtain ⟨k,hkn,hk⟩ := h n
    exact ⟨k-n,by rwa [Nat.sub_add_cancel hkn]⟩

theorem canonicalBaseDigits_floor {b : ℕ} [NeZero b] {a : ℕ → Fin b}
    (ha : CanonicalBaseDigits a) (n : ℕ) :
    ⌊(b : ℝ)^n*Real.ofDigits a⌋₊ = baseDigitPrefix a n := by
  have hb : 0 < (b : ℝ)^n := pow_pos (by exact_mod_cast NeZero.pos b) _
  have h := Real.ofDigits_eq_sum_add_ofDigits a n
  have he : (b : ℝ)^n*Real.ofDigits a =
      (baseDigitPrefix a n : ℝ)+Real.ofDigits (fun k => a (k+n)) := by
    rw [h,mul_add,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,← baseDigitPrefix_eq_sum a]
  apply (Nat.floor_eq_iff (mul_nonneg hb.le (Real.ofDigits_nonneg _))).mpr
  rw [he]
  exact ⟨le_add_of_nonneg_right (Real.ofDigits_nonneg _),add_lt_add_of_le_of_lt le_rfl (ha n)⟩

theorem digits_ofDigits_canonical {b : ℕ} [NeZero b] {a : ℕ → Fin b}
    (ha : CanonicalBaseDigits a) : Real.digits (Real.ofDigits a) b = a := by
  funext n
  apply Fin.ext
  rw [Real.digits,Fin.val_ofNat,mul_comm,canonicalBaseDigits_floor ha,baseDigitPrefix,
    Nat.mul_add_mod,Nat.mod_eq_of_lt (a n).isLt]

theorem canonicalBaseDigits_digits {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    CanonicalBaseDigits (Real.digits x b) := by
  intro n
  have hp : 0 < (b : ℝ)^n := by positivity
  have he := Real.ofDigits_eq_sum_add_ofDigits (Real.digits x b) n
  rw [Real.ofDigits_digits hb hx] at he
  have hsum := Real.ofDigits_digits_sum_eq (b := b) hx n
  have hf : (b : ℝ)^n*x = (⌊(b : ℝ)^n*x⌋₊ : ℝ)+
      Real.ofDigits (fun j => Real.digits x b (j+n)) := by
    nth_rw 1 [he]
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,hsum]
  have hlt := Nat.lt_floor_add_one ((b : ℝ)^n*x)
  linarith

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev coordinateBase (i : M.Index) : ℕ := 2^M.weight i

theorem one_lt_coordinateBase (i : M.Index) : 1 < M.coordinateBase i :=
  Nat.one_lt_pow (M.positive i).ne' (by decide)

instance coordinateBase_neZero (i : M.Index) : NeZero (M.coordinateBase i) :=
  ⟨(zero_lt_one.trans (M.one_lt_coordinateBase i)).ne'⟩

def coordinateStream (e : ℕ → M.Digit) (i : M.Index) : ℕ → Fin (M.coordinateBase i) :=
  fun n => M.digitFinEquiv (e n) i

def digitParameter (e : ℕ → M.Digit) (i : M.Index) : ℝ := Real.ofDigits (M.coordinateStream e i)

def digitStreamOf (t : M.Index → ℝ) (n : ℕ) : M.Digit :=
  M.digitFinEquiv.symm (fun i => Real.digits (t i) (M.coordinateBase i) n)

theorem coordinateStream_of (t : M.Index → ℝ) (i : M.Index) :
    M.coordinateStream (M.digitStreamOf t) i = Real.digits (t i) (M.coordinateBase i) := by
  funext n
  simp [coordinateStream,digitStreamOf]

def unitCoordinateCube : Set (M.Index → ℝ) := {t | ∀ i, t i ∈ Set.Ico (0 : ℝ) 1}

def canonicalDigitStream : Set (ℕ → M.Digit) := {e | ∀ i, CanonicalBaseDigits (M.coordinateStream e i)}

theorem digitParameter_mem (e : ℕ → M.Digit) (he : e ∈ M.canonicalDigitStream) :
    M.digitParameter e ∈ M.unitCoordinateCube := by
  intro i
  have ht := he i 0
  exact ⟨Real.ofDigits_nonneg _,by simpa only [Nat.add_zero,digitParameter] using ht⟩

theorem digitStreamOf_canonical (t : M.Index → ℝ) (ht : t ∈ M.unitCoordinateCube) :
    M.digitStreamOf t ∈ M.canonicalDigitStream := by
  intro i
  rw [M.coordinateStream_of]
  exact canonicalBaseDigits_digits (M.one_lt_coordinateBase i) (ht i)

theorem digitParameter_streamOf (t : M.Index → ℝ) (ht : t ∈ M.unitCoordinateCube) :
    M.digitParameter (M.digitStreamOf t) = t := by
  funext i
  rw [digitParameter,M.coordinateStream_of,Real.ofDigits_digits (M.one_lt_coordinateBase i) (ht i)]

theorem digitStreamOf_parameter (e : ℕ → M.Digit) (he : e ∈ M.canonicalDigitStream) :
    M.digitStreamOf (M.digitParameter e) = e := by
  funext n
  apply M.digitFinEquiv.injective
  funext i
  change (M.coordinateStream (M.digitStreamOf (M.digitParameter e)) i) n = _
  rw [M.coordinateStream_of,digitParameter,digits_ofDigits_canonical (he i)]
  rfl

def digitCoordinates : M.canonicalDigitStream ≃ M.unitCoordinateCube where
  toFun e := ⟨M.digitParameter e.val,M.digitParameter_mem e.val e.property⟩
  invFun t := ⟨M.digitStreamOf t.val,M.digitStreamOf_canonical t.val t.property⟩
  left_inv e := Subtype.ext (M.digitStreamOf_parameter _ e.property)
  right_inv t := Subtype.ext (M.digitParameter_streamOf _ t.property)

def digitRestrict (w : ℕ) (e : M.Digit) : M.Digit :=
  ⟨⟨fun i => if M.weight i < w then e.val.coord i else 0⟩,fun i => by
    by_cases hi : M.weight i < w
    · simpa [hi] using e.property i
    · simpa [hi] using M.digitBase_pos i⟩

theorem digitIncrement_restricted_coord (e : ℕ → M.Digit) (n w : ℕ) (i : M.Index) :
    (M.digitIncrement (fun k => M.digitRestrict w (e k)) n).coord i =
      if M.weight i < w then (M.digitIncrement e n).coord i else 0 := by
  by_cases hi : M.weight i < w <;> simp [digitIncrement,digitReal,dilate,coeffMap,digitRestrict,hi]

theorem digitPrefix_low_congr (e f : ℕ → M.Digit) (w : ℕ)
    (h : ∀ n i, M.weight i < w → (e n).val.coord i = (f n).val.coord i) (n : ℕ) :
    ∀ i, M.weight i < w → (M.digitPrefix e n).coord i = (M.digitPrefix f n).coord i := by
  induction n with
  | zero => simp only [M.digitPrefix_zero,implies_true]
  | succ n ih =>
    intro i hi
    have hInc (j : M.Index) (hj : M.weight j < w) :
        (M.digitIncrement e n).coord j = (M.digitIncrement f n).coord j := by
      simp [digitIncrement,digitReal,dilate,coeffMap,h n j hj]
    have hCorr := M.correction_eval_congr_below (R := ℝ) i
      (x := Sum.elim (M.digitIncrement e n).coord (M.digitPrefix e n).coord)
      (y := Sum.elim (M.digitIncrement f n).coord (M.digitPrefix f n).coord)
      (fun j hj => by cases j with
        | inl j => exact hInc j (hj.trans hi)
        | inr j => exact ih j (hj.trans hi))
    rw [M.digitPrefix_succ,M.digitPrefix_succ]
    change (M.product _ _).coord i = (M.product _ _).coord i
    simp only [product,hInc i hi,ih i hi,hCorr]

theorem digitIncrement_coord (e : ℕ → M.Digit) (n : ℕ) (i : M.Index) :
    (M.digitIncrement e n).coord i = Real.ofDigitsTerm (M.coordinateStream e i) n := by
  have he : (((M.coordinateStream e i n : Fin (M.coordinateBase i)) : ℕ) : ℤ) = (e n).val.coord i :=
    Int.toNat_of_nonneg ((e n).property i).1
  have he' : (((M.coordinateStream e i n : Fin (M.coordinateBase i)) : ℕ) : ℝ) = ((e n).val.coord i : ℝ) := by
    exact_mod_cast he
  rw [digitIncrement,digitReal,Real.ofDigitsTerm]
  change ((1/2 : ℝ)^(n+1))^M.weight i*((e n).val.coord i : ℝ) =
    ((M.coordinateStream e i n : ℕ) : ℝ)*(((2^M.weight i : ℕ) : ℝ)^(n+1))⁻¹
  rw [he',Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,inv_pow,← pow_mul,← pow_mul,
    Nat.mul_comm (n+1),mul_comm]

theorem digitPrefix_triangular (e : ℕ → M.Digit) (i : M.Index) (n : ℕ) :
    (M.digitPrefix e n).coord i =
      (M.digitPrefix (fun k => M.digitRestrict (M.weight i) (e k)) n).coord i+
        ∑ j ∈ range n, Real.ofDigitsTerm (M.coordinateStream e i) j := by
  let f := fun k => M.digitRestrict (M.weight i) (e k)
  have hf : ∀ n j, M.weight j < M.weight i → (e n).val.coord j = (f n).val.coord j := by
    intro n j hj
    simp [f,digitRestrict,hj]
  induction n with
  | zero => simp [M.digitPrefix_zero]
  | succ n ih =>
    have hCorr := M.correction_eval_congr_below (R := ℝ) i
      (x := Sum.elim (M.digitIncrement e n).coord (M.digitPrefix e n).coord)
      (y := Sum.elim (M.digitIncrement f n).coord (M.digitPrefix f n).coord)
      (fun j hj => by cases j with
        | inl j => exact ((M.digitIncrement_restricted_coord e n (M.weight i) j).trans (if_pos hj)).symm
        | inr j => exact M.digitPrefix_low_congr e f (M.weight i) hf n j hj)
    rw [M.digitPrefix_succ,M.digitPrefix_succ,sum_range_succ]
    change (M.product (M.digitIncrement e n) (M.digitPrefix e n)).coord i =
      (M.product (M.digitIncrement f n) (M.digitPrefix f n)).coord i+_
    simp only [product,hCorr,ih,M.digitIncrement_coord e n i]
    have hz : (M.digitIncrement f n).coord i = 0 := by
      change (M.digitIncrement (fun k => M.digitRestrict (M.weight i) (e k)) n).coord i = 0
      rw [M.digitIncrement_restricted_coord,if_neg (lt_irrefl _)]
    rw [hz]
    ring

def digitOffset (e : ℕ → M.Digit) (i : M.Index) : ℝ :=
  (M.digitLimit (fun n => M.digitRestrict (M.weight i) (e n))).coord i

theorem digitLimit_triangular (e : ℕ → M.Digit) (i : M.Index) :
    (M.digitLimit e).coord i = M.digitParameter e i+M.digitOffset e i := by
  let f := fun n => M.digitRestrict (M.weight i) (e n)
  have hsum : Tendsto (fun n => ∑ j ∈ range n, Real.ofDigitsTerm (M.coordinateStream e i) j) atTop
      (𝓝 (M.digitParameter e i)) := Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  have ht := (M.tendsto_digitPrefix f i).add hsum
  rw [add_comm] at ht
  exact tendsto_nhds_unique (M.tendsto_digitPrefix e i) (ht.congr fun n => (M.digitPrefix_triangular e i n).symm)

def digitParameterOffset (t : M.Index → ℝ) (i : M.Index) : ℝ := M.digitOffset (M.digitStreamOf t) i

theorem digitParameterOffset_congr (t s : M.Index → ℝ) (i : M.Index)
    (h : ∀ j, M.weight j < M.weight i → t j = s j) :
    M.digitParameterOffset t i = M.digitParameterOffset s i := by
  have he : (fun n => M.digitRestrict (M.weight i) (M.digitStreamOf t n)) =
      (fun n => M.digitRestrict (M.weight i) (M.digitStreamOf s n)) := by
    funext n
    apply Subtype.ext
    ext j
    change (if M.weight j < M.weight i then (M.digitStreamOf t n).val.coord j else 0) = _
    by_cases hj : M.weight j < M.weight i
    · simp only [digitRestrict,hj,ite_eq_left]
      change (((Real.digits (t j) (M.coordinateBase j) n : ℕ) : ℤ)) =
        (((Real.digits (s j) (M.coordinateBase j) n : ℕ) : ℤ))
      rw [h j hj]
    · simp [digitRestrict,hj]
  unfold digitParameterOffset digitOffset
  rw [he]

theorem digitParameterOffset_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : M.Index → ℝ, ∀ i, |M.digitParameterOffset t i| ≤ C := by
  obtain ⟨C,hC,hG⟩ := M.digitPrefix_uniformGauge
  refine ⟨C^d,pow_nonneg (zero_le_one.trans hC) _,fun t i => ?_⟩
  let e := fun n => M.digitRestrict (M.weight i) (M.digitStreamOf t n)
  have hUpper (n : ℕ) : |(M.digitPrefix e n).coord i| ≤ C^d :=
    ((M.gauge_le_iff _ (zero_le_one.trans hC)).mp (hG e n) i).trans
      (pow_le_pow_right₀ hC (M.bound i))
  exact le_of_tendsto ((continuous_abs.tendsto _).comp (M.tendsto_digitPrefix e i)) (Eventually.of_forall hUpper)

theorem digitParameterOffset_weight_one (t : M.Index → ℝ) (i : M.Index) (hi : M.weight i = 1) :
    M.digitParameterOffset t i = 0 := by
  let e := fun n => M.digitRestrict (M.weight i) (M.digitStreamOf t n)
  have hz (n : ℕ) : M.digitPrefix e n = 1 := by
    induction n with
    | zero => exact M.digitPrefix_zero e
    | succ n ih =>
      rw [M.digitPrefix_succ,ih,mul_one]
      ext j
      change (M.digitIncrement (fun n => M.digitRestrict (M.weight i) (M.digitStreamOf t n)) n).coord j = 0
      rw [M.digitIncrement_restricted_coord,hi,if_neg (Nat.one_le_of_lt (M.positive j)).not_gt]
  have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ((M.digitLimit e).coord i)) := by
    simpa only [hz,show (1 : M.Point ℝ).coord i = 0 from rfl] using M.tendsto_digitPrefix e i
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem measurable_eval_correction {Y : Type*} [MeasurableSpace Y] (i : M.Index)
    (z : Y → M.Index ⊕ M.Index → ℝ) (hz : ∀ j, Measurable (fun y => z y j)) :
    Measurable (fun y => (M.correction i).eval₂ (Int.castRingHom ℝ) (z y)) := by
  simp only [MvPolynomial.eval₂_eq]
  exact Finset.measurable_sum _ fun m _ => measurable_const.mul
    (Finset.measurable_prod _ fun j _ => (hz j).pow_const (m j))

theorem measurable_digitPrefix_family {Y : Type*} [MeasurableSpace Y]
    (e : Y → ℕ → M.Digit)
    (he : ∀ n i, Measurable (fun y => ((e y n).val.coord i : ℝ))) (n : ℕ) (i : M.Index) :
    Measurable (fun y => (M.digitPrefix (e y) n).coord i) := by
  induction n generalizing i with
  | zero => simpa only [M.digitPrefix_zero,show (1 : M.Point ℝ).coord i = 0 from rfl] using
      measurable_const (a := (0 : ℝ))
  | succ n ih =>
    have hStep (j : M.Index) : Measurable (fun y => (M.digitIncrement (e y) n).coord j) :=
      measurable_const.mul (he n j)
    simp only [M.digitPrefix_succ]
    change Measurable (fun y => (M.product (M.digitIncrement (e y) n) (M.digitPrefix (e y) n)).coord i)
    unfold product
    exact ((hStep i).add (ih i)).add (M.measurable_eval_correction i _ (fun j => by
      cases j with
      | inl j => exact hStep j
      | inr j => exact ih j))

theorem measurable_digitParameterOffset (i : M.Index) :
    Measurable (fun t : M.Index → ℝ => M.digitParameterOffset t i) := by
  let e := fun (t : M.Index → ℝ) n => M.digitRestrict (M.weight i) (M.digitStreamOf t n)
  have hdigit (n : ℕ) (j : M.Index) :
      Measurable (fun t : M.Index → ℝ => ((e t n).val.coord j : ℝ)) := by
    by_cases hj : M.weight j < M.weight i
    · have hm : Measurable (fun t : M.Index → ℝ => ⌊t j*(M.coordinateBase j : ℝ)^(n+1)⌋₊) :=
        Nat.measurable_floor.comp ((measurable_pi_apply j).mul measurable_const)
      have hv : Measurable (fun k : ℕ => ((Fin.ofNat (M.coordinateBase j) k : Fin (M.coordinateBase j)) : ℝ)) :=
        Measurable.of_discrete
      simp only [e,digitRestrict,hj,ite_eq_left]
      change Measurable (fun t : M.Index → ℝ => (((Real.digits (t j) (M.coordinateBase j) n : ℕ) : ℤ) : ℝ))
      simp only [Real.digits,Int.cast_natCast]
      exact hv.comp hm
    · simpa [e,digitRestrict,hj] using measurable_const (a := (0 : ℝ))
  change Measurable (fun t : M.Index → ℝ => (M.digitLimit (e t)).coord i)
  apply measurable_of_tendsto_metrizable (fun n => M.measurable_digitPrefix_family e hdigit n i)
  exact tendsto_pi_nhds.mpr fun t => M.tendsto_digitPrefix (e t) i

theorem digitLimit_streamOf (t : M.Index → ℝ) (ht : t ∈ M.unitCoordinateCube) (i : M.Index) :
    (M.digitLimit (M.digitStreamOf t)).coord i = t i+M.digitParameterOffset t i := by
  rw [M.digitLimit_triangular,M.digitParameter_streamOf t ht]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def tilePoint (t : M.unitCoordinateCube) : M.Point ℝ := M.digitLimit (M.digitStreamOf t.val)

theorem tilePoint_coord (t : M.unitCoordinateCube) (i : M.Index) :
    (M.tilePoint t).coord i = t.val i+M.digitParameterOffset t.val i :=
  M.digitLimit_streamOf t.val t.property i

def realDigitTile : Set (M.Point ℝ) := Set.range M.tilePoint

structure TileParts where
  parameter : ℝ
  lattice : ℤ
  tile : ℝ

theorem tileWeightOrder : WellFounded (fun i j : M.Index => M.weight i < M.weight j) :=
  (measure M.weight).wf

def tileCorrection (i : M.Index) (w : M.Index → ℝ) (p : M.Index → ℤ) : ℝ :=
  (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim w (fun j => (p j : ℝ)))

def tileDivisionStage (x : M.Point ℝ) (i : M.Index)
    (lower : ∀ j : M.Index, M.weight j < M.weight i → TileParts) : TileParts := by
  classical
  let t (j : M.Index) := if h : M.weight j < M.weight i then (lower j h).parameter else 0
  let p (j : M.Index) := if h : M.weight j < M.weight i then (lower j h).lattice else 0
  let w (j : M.Index) := if h : M.weight j < M.weight i then (lower j h).tile else 0
  let offset := M.digitParameterOffset t i
  let r := x.coord i-offset-M.tileCorrection i w p
  exact ⟨Int.fract r,⌊r⌋,Int.fract r+offset⟩

def tileParts (x : M.Point ℝ) : M.Index → TileParts :=
  M.tileWeightOrder.fix (M.tileDivisionStage x)

def tileParameter (x : M.Point ℝ) : M.Index → ℝ := fun i => (M.tileParts x i).parameter

def tileLattice (x : M.Point ℝ) : M.Point ℤ := ⟨fun i => (M.tileParts x i).lattice⟩

def tileComponent (x : M.Point ℝ) : M.Point ℝ := ⟨fun i => (M.tileParts x i).tile⟩

theorem tileParts_apply (x : M.Point ℝ) (i : M.Index) :
    let offset := M.digitParameterOffset (M.tileParameter x) i
    let r := x.coord i-offset-M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord
    M.tileParts x i = ⟨Int.fract r,⌊r⌋,Int.fract r+offset⟩ := by
  classical
  dsimp only
  conv_lhs =>
    unfold tileParts
    rw [WellFounded.fix_eq]
  unfold tileDivisionStage
  have hoff : M.digitParameterOffset (fun j =>
      if M.weight j < M.weight i then (M.tileParts x j).parameter else 0) i =
      M.digitParameterOffset (M.tileParameter x) i :=
    M.digitParameterOffset_congr _ _ i (fun j hj => if_pos hj)
  have hcorr : M.tileCorrection i
        (fun j => if M.weight j < M.weight i then (M.tileParts x j).tile else 0)
        (fun j => if M.weight j < M.weight i then (M.tileParts x j).lattice else 0) =
      M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord := by
    unfold tileCorrection
    apply M.correction_eval_congr_below
    intro j hj
    cases j with
    | inl j => exact if_pos hj
    | inr j => exact congrArg (fun k : ℤ => (k : ℝ)) (if_pos hj)
  change TileParts.mk _ _ _ = _
  rw [← hoff,← hcorr]
  rfl

theorem tileParameter_mem (x : M.Point ℝ) : M.tileParameter x ∈ M.unitCoordinateCube := by
  intro i
  change (M.tileParts x i).parameter ∈ Set.Ico (0 : ℝ) 1
  rw [M.tileParts_apply]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem tileComponent_from_parameter (x : M.Point ℝ) :
    M.tileComponent x = M.tilePoint ⟨M.tileParameter x,M.tileParameter_mem x⟩ := by
  ext i
  rw [M.tilePoint_coord]
  change (M.tileParts x i).tile = (M.tileParts x i).parameter+_
  rw [M.tileParts_apply]

def latticeReal (p : M.Point ℤ) : M.Point ℝ := M.coeffMap (Int.castRingHom ℝ) p

theorem tile_decomposition (x : M.Point ℝ) :
    M.tileComponent x*M.latticeReal (M.tileLattice x) = x := by
  ext i
  change (M.tileParts x i).tile + ((M.tileParts x i).lattice : ℝ)+
    M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord = x.coord i
  let h := M.digitParameterOffset (M.tileParameter x) i
  let c := M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord
  let r := x.coord i-h-c
  rw [M.tileParts_apply]
  change (Int.fract r+h)+(⌊r⌋ : ℝ)+c = _
  rw [show (Int.fract r+h)+(⌊r⌋ : ℝ)+c = (Int.fract r+⌊r⌋)+h+c by ring,
    Int.fract_add_floor]
  dsimp [r]
  ring

theorem tileParts_join (t : M.unitCoordinateCube) (p : M.Point ℤ) (i : M.Index) :
    M.tileParts (M.tilePoint t*M.latticeReal p) i =
      ⟨t.val i,p.coord i,(M.tilePoint t).coord i⟩ := by
  let x := M.tilePoint t*M.latticeReal p
  change M.tileParts x i = _
  induction i using M.tileWeightOrder.induction with
  | h i ih =>
    have ht (j : M.Index) (hj : M.weight j < M.weight i) :
        M.tileParameter x j = t.val j := congrArg TileParts.parameter (ih j hj)
    have hoff := M.digitParameterOffset_congr _ _ i ht
    have hcorr : M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord =
        M.tileCorrection i (M.tilePoint t).coord p.coord := by
      unfold tileCorrection
      apply M.correction_eval_congr_below
      intro j hj
      cases j with
      | inl j => exact congrArg TileParts.tile (ih j hj)
      | inr j => exact congrArg (fun a : TileParts => (a.lattice : ℝ)) (ih j hj)
    have hX : x.coord i = (M.tilePoint t).coord i+(p.coord i : ℝ)+
        M.tileCorrection i (M.tilePoint t).coord p.coord := rfl
    have hr : x.coord i-M.digitParameterOffset (M.tileParameter x) i-
        M.tileCorrection i (M.tileComponent x).coord (M.tileLattice x).coord = (p.coord i : ℝ)+t.val i := by
      rw [hX,hoff,hcorr,M.tilePoint_coord]
      ring
    have hFloor : ⌊t.val i⌋ = 0 := Int.floor_eq_zero_iff.mpr (t.property i)
    have hFract : Int.fract (t.val i) = t.val i := by simp [Int.fract,hFloor]
    rw [M.tileParts_apply,hr,Int.floor_intCast_add,Int.fract_intCast_add,hFloor,add_zero,hFract,hoff,M.tilePoint_coord]

def divideRealTile : M.unitCoordinateCube × M.Point ℤ ≃ M.Point ℝ where
  toFun p := M.tilePoint p.1 * M.latticeReal p.2
  invFun x := (⟨M.tileParameter x,M.tileParameter_mem x⟩,M.tileLattice x)
  left_inv := by
    rintro ⟨t,p⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact congrArg TileParts.parameter (M.tileParts_join t p i)
    · ext i
      exact congrArg TileParts.lattice (M.tileParts_join t p i)
  right_inv x := by
    change M.tilePoint ⟨M.tileParameter x,M.tileParameter_mem x⟩*M.latticeReal (M.tileLattice x) = x
    rw [← M.tileComponent_from_parameter]
    exact M.tile_decomposition x

set_option maxHeartbeats 500000 in
theorem realDigitTile_translates (x : M.Point ℝ) :
    ∃! p : M.Point ℤ, ∃ w ∈ M.realDigitTile, w*M.latticeReal p = x := by
  obtain ⟨⟨t,p⟩,rfl⟩ := M.divideRealTile.surjective x
  refine ⟨p,⟨M.tilePoint t,⟨t,rfl⟩,rfl⟩,?_⟩
  rintro q ⟨w,⟨u,rfl⟩,he⟩
  change M.divideRealTile (u,q) = M.divideRealTile (t,p) at he
  exact congrArg Prod.snd (M.divideRealTile.injective he)

theorem measurable_tileParts (i : M.Index) :
    Measurable (fun x : M.Index → ℝ => (M.tileParts ⟨x⟩ i).parameter) ∧
    Measurable (fun x : M.Index → ℝ => (M.tileParts ⟨x⟩ i).lattice) ∧
    Measurable (fun x : M.Index → ℝ => (M.tileParts ⟨x⟩ i).tile) := by
  classical
  induction i using M.tileWeightOrder.induction with
  | h i ih =>
    let t (x : M.Index → ℝ) (j : M.Index) :=
      if M.weight j < M.weight i then (M.tileParts ⟨x⟩ j).parameter else 0
    let p (x : M.Index → ℝ) (j : M.Index) :=
      if M.weight j < M.weight i then (M.tileParts ⟨x⟩ j).lattice else 0
    let w (x : M.Index → ℝ) (j : M.Index) :=
      if M.weight j < M.weight i then (M.tileParts ⟨x⟩ j).tile else 0
    have ht : Measurable t := by
      apply measurable_pi_lambda
      intro j
      by_cases hj : M.weight j < M.weight i
      · simpa only [t,if_pos hj] using (ih j hj).1
      · simp only [t,if_neg hj]
        exact measurable_const
    have hp (j : M.Index) : Measurable (fun x => p x j) := by
      by_cases hj : M.weight j < M.weight i
      · simpa only [p,if_pos hj] using (ih j hj).2.1
      · simp only [p,if_neg hj]
        exact measurable_const
    have hw (j : M.Index) : Measurable (fun x => w x j) := by
      by_cases hj : M.weight j < M.weight i
      · simpa only [w,if_pos hj] using (ih j hj).2.2
      · simp only [w,if_neg hj]
        exact measurable_const
    let offset x := M.digitParameterOffset (t x) i
    let r (x : M.Index → ℝ) := x i-offset x-M.tileCorrection i (w x) (p x)
    have ho : Measurable offset := (M.measurable_digitParameterOffset i).comp ht
    have hc : Measurable (fun x => M.tileCorrection i (w x) (p x)) := by
      unfold tileCorrection
      apply M.measurable_eval_correction
      intro j
      cases j with
      | inl j => exact hw j
      | inr j => exact (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (hp j)
    have hr : Measurable r := ((measurable_pi_apply i).sub ho).sub hc
    have he (x : M.Index → ℝ) : M.tileParts ⟨x⟩ i = ⟨Int.fract (r x),⌊r x⌋,Int.fract (r x)+offset x⟩ := by
      conv_lhs =>
        unfold tileParts
        rw [WellFounded.fix_eq]
      rfl
    simp_rw [he]
    have hFloor := Int.measurable_floor.comp hr
    have hfract : Measurable (fun x => Int.fract (r x)) :=
      hr.sub ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp hFloor)
    exact ⟨hfract,hFloor,hfract.add ho⟩

theorem latticeReal_one : M.latticeReal (1 : M.Point ℤ) = 1 := by
  change M.coeffMap (Int.castRingHom ℝ) (M.origin : M.Point ℤ) = M.origin
  exact M.coeffMap_origin _

theorem mem_realDigitTile_iff (x : M.Point ℝ) : x ∈ M.realDigitTile ↔ M.tileLattice x = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    have h := M.tileParts_join t (1 : M.Point ℤ)
    rw [M.latticeReal_one,mul_one] at h
    ext i
    exact congrArg TileParts.lattice (h i)
  · intro hp
    have hx := M.tile_decomposition x
    rw [hp,M.latticeReal_one,mul_one] at hx
    exact ⟨⟨M.tileParameter x,M.tileParameter_mem x⟩,(M.tileComponent_from_parameter x).symm.trans hx⟩

theorem measurableSet_realDigitTile :
    MeasurableSet {x : M.Index → ℝ | (⟨x⟩ : M.Point ℝ) ∈ M.realDigitTile} := by
  classical
  letI := M.finiteIndex
  have he : {x : M.Index → ℝ | (⟨x⟩ : M.Point ℝ) ∈ M.realDigitTile} =
      ⋂ i : M.Index, {x : M.Index → ℝ | (M.tileParts ⟨x⟩ i).lattice = 0} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,M.mem_realDigitTile_iff]
    constructor
    · intro h i
      exact congrArg (fun p : M.Point ℤ => p.coord i) h
    · intro h
      ext i
      exact h i
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (M.measurable_tileParts i).2.1 measurable_const

theorem tileOffset_injective :
    Function.Injective (fun x : M.Index → ℝ => fun j => x j+M.digitParameterOffset x j) := by
  intro x y h
  funext i
  induction i using M.tileWeightOrder.induction with
  | h i ih =>
    have he := congrFun h i
    change x i+M.digitParameterOffset x i = y i+M.digitParameterOffset y i at he
    rw [M.digitParameterOffset_congr x y i ih,add_left_inj] at he
    exact he

theorem volume_realDigitTile :
    letI := M.finiteIndex
    volume {x : M.Index → ℝ | (⟨x⟩ : M.Point ℝ) ∈ M.realDigitTile} = 1 := by
  classical
  letI := M.finiteIndex
  let T := triangularShift univ (fun i x => M.digitParameterOffset x i)
  have hT : MeasurePreserving T volume volume :=
    triangularShift_preserves M.weight _ M.measurable_digitParameterOffset
      (fun i x y h => M.digitParameterOffset_congr x y i h) univ
  let W : Set (M.Index → ℝ) := {x | (⟨x⟩ : M.Point ℝ) ∈ M.realDigitTile}
  have hPre : T ⁻¹' W = M.unitCoordinateCube := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht⟩ : (⟨T x⟩ : M.Point ℝ) ∈ Set.range M.tilePoint := hx
      have hcoords : (fun j => t.val j+M.digitParameterOffset t.val j) =
          fun j => x j+M.digitParameterOffset x j := by
        funext i
        simpa only [M.tilePoint_coord,T,triangularShift,mem_univ,ite_true] using
          congrArg (fun p : M.Point ℝ => p.coord i) ht
      exact (M.tileOffset_injective hcoords) ▸ t.property
    · intro hx
      refine ⟨⟨x,hx⟩,?_⟩
      ext i
      simpa only [T,triangularShift,mem_univ,ite_true] using M.tilePoint_coord ⟨x,hx⟩ i
  have he := hT.measure_preimage M.measurableSet_realDigitTile.nullMeasurableSet
  change volume (T ⁻¹' W) = volume W at he
  rw [hPre] at he
  change volume W = 1
  rw [← he]
  have hCube : M.unitCoordinateCube = Set.pi Set.univ (fun _ : M.Index => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [unitCoordinateCube,Set.mem_pi]
  rw [hCube,volume_pi_pi]
  simp

theorem realDigitTile_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ M.realDigitTile, ∀ i, |w.coord i| ≤ C := by
  obtain ⟨C,hC,hB⟩ := M.digitParameterOffset_bounded
  refine ⟨1+C,by positivity,?_⟩
  rintro _ ⟨t,rfl⟩ i
  rw [M.tilePoint_coord]
  exact (abs_add_le _ _).trans
    (add_le_add (by rw [abs_of_nonneg (t.property i).1]; exact (t.property i).2.le) (hB t.val i))

theorem one_mem_realDigitTile : (1 : M.Point ℝ) ∈ M.realDigitTile := by
  let t : M.unitCoordinateCube := ⟨0,fun _ => ⟨le_rfl,zero_lt_one⟩⟩
  let e := M.digitStreamOf t.val
  refine ⟨t,?_⟩
  have hzero (n : ℕ) (i : M.Index) : (e n).val.coord i = 0 := by
    change (((Real.digits 0 (M.coordinateBase i) n : ℕ) : ℤ)) = 0
    simp [Real.digits,Fin.val_ofNat]
  have hp (n : ℕ) : M.digitPrefix e n = 1 := by
    induction n with
    | zero => exact M.digitPrefix_zero e
    | succ n ih =>
      rw [M.digitPrefix_succ,ih,mul_one]
      ext i
      change ((1/2 : ℝ)^(n+1))^M.weight i*((e n).val.coord i : ℝ) = 0
      simp [hzero]
  ext i
  change (M.digitLimit e).coord i = 0
  have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ((M.digitLimit e).coord i)) := by
    simpa only [hp,show (1 : M.Point ℝ).coord i = 0 from rfl] using M.tendsto_digitPrefix e i
  exact tendsto_nhds_unique ht tendsto_const_nhds

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]

def CellDigits : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => CellDigits n × M.Digit

instance cellDigitsFintype (n : ℕ) : Fintype (M.CellDigits n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype ((M.CellDigits n) × M.Digit); infer_instance

def cellPoint : (n : ℕ) → M.CellDigits n → M.Point ℤ
  | 0, _ => 1
  | n+1, p => cellPoint n p.1 * M.dilate ((2 : ℤ)^n) p.2.val

def cellDivision : (n : ℕ) → M.CellDigits n × M.Point ℤ ≃ M.Point ℤ
  | 0 => Equiv.punitProd _
  | n+1 => (Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) M.divideDigit).trans (cellDivision n))

theorem cellDivision_apply (n : ℕ) (c : M.CellDigits n) (g : M.Point ℤ) :
    M.cellDivision n (c,g) = M.cellPoint n c*M.dilate ((2 : ℤ)^n) g := by
  induction n generalizing g with
  | zero =>
    change g = 1*M.dilate ((2 : ℤ)^0) g
    simp [M.dilate_one]
  | succ n ih =>
    rcases c with ⟨p,e⟩
    change M.cellDivision n (p,M.digitJoin e g) =
      (M.cellPoint n p*M.dilate ((2 : ℤ)^n) e.val)*M.dilate ((2 : ℤ)^(n+1)) g
    rw [ih]
    have he : M.dilate ((2 : ℤ)^n) (M.digitJoin e g) =
        M.dilate ((2 : ℤ)^n) e.val*M.dilate ((2 : ℤ)^(n+1)) g := by
      unfold digitJoin
      rw [M.dilate_product,M.dilate_comp,pow_succ]
      rfl
    rw [he,mul_assoc]

theorem dilate_group_one (r : ℤ) : M.dilate r (1 : M.Point ℤ) = 1 := by
  ext i
  change r^M.weight i*0 = 0
  exact mul_zero _

theorem cellPoint_injective (n : ℕ) : Function.Injective (M.cellPoint n) := by
  intro p q h
  have he : M.cellDivision n (p,1) = M.cellDivision n (q,1) := by
    rw [M.cellDivision_apply,M.cellDivision_apply,M.dilate_group_one,mul_one,mul_one,h]
  exact congrArg Prod.fst ((M.cellDivision n).injective he)

def cellRepresentatives (n : ℕ) : Finset (M.Point ℤ) := by
  classical
  exact univ.image (M.cellPoint n)

theorem cellRepresentatives_eq_image (n : ℕ) :
    (M.cellRepresentatives n : Set (M.Point ℤ)) = Set.range (M.cellPoint n) := by
  classical
  ext g
  simp [cellRepresentatives]

theorem card_cellRepresentatives (n : ℕ) :
    (M.cellRepresentatives n).card = (2^n)^M.homogeneousDimension := by
  classical
  have hc (k : ℕ) : Fintype.card (M.CellDigits k) = (2^M.homogeneousDimension)^k := by
    induction k with
    | zero => exact Fintype.card_punit
    | succ k ih =>
      change Fintype.card (M.CellDigits k × M.Digit) = _
      rw [Fintype.card_prod,ih,M.card_digit,pow_succ]
  rw [cellRepresentatives,card_image_of_injective _ (M.cellPoint_injective n),card_univ,hc,← pow_mul,← pow_mul,
    Nat.mul_comm]

theorem cellRepresentatives_zero : M.cellRepresentatives 0 = {1} := by
  classical
  ext g
  haveI : Nonempty (M.CellDigits 0) := ⟨PUnit.unit⟩
  simp [cellRepresentatives,cellPoint,eq_comm]

theorem cellRepresentatives_succ (n : ℕ) (g : M.Point ℤ) :
    g ∈ M.cellRepresentatives (n+1) ↔
      ∃ (p : M.Point ℤ), p ∈ M.cellRepresentatives n ∧
        ∃ e : M.Digit, p*M.dilate ((2 : ℤ)^n) e.val = g := by
  classical
  simp only [cellRepresentatives,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨p,e⟩,rfl⟩
    exact ⟨_,⟨p,rfl⟩,e,rfl⟩
  · rintro ⟨_,⟨p,rfl⟩,e,rfl⟩
    exact ⟨(p,e),rfl⟩

def digitCell (n : ℕ) (g : M.Point ℤ) : Set (M.Point ℤ) :=
  Set.range (fun c : M.CellDigits n => M.cellDivision n (c,g))

theorem digitCell_disjoint (n : ℕ) : Pairwise (fun g h : M.Point ℤ => Disjoint (M.digitCell n g) (M.digitCell n h)) := by
  intro g h hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  exact hne (congrArg Prod.snd ((M.cellDivision n).injective hq.symm))

theorem iUnion_digitCell (n : ℕ) : ⋃ g, M.digitCell n g = Set.univ := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  obtain ⟨⟨p,g⟩,rfl⟩ := (M.cellDivision n).surjective x
  exact ⟨g,p,rfl⟩

theorem digitCell_children (n : ℕ) (g : M.Point ℤ) :
    M.digitCell (n+1) g = ⋃ e : M.Digit, M.digitCell n (M.digitJoin e g) := by
  ext x
  simp only [digitCell,Set.mem_iUnion,Set.mem_range]
  constructor
  · rintro ⟨⟨p,e⟩,rfl⟩
    exact ⟨e,p,rfl⟩
  · rintro ⟨e,p,rfl⟩
    exact ⟨(p,e),rfl⟩

theorem digitCell_le_or_disjoint {n m : ℕ} (hnm : n ≤ m) (g h : M.Point ℤ) :
    M.digitCell n g ⊆ M.digitCell m h ∨ Disjoint (M.digitCell n g) (M.digitCell m h) := by
  classical
  induction m, hnm using Nat.le_induction generalizing h with
  | base =>
    by_cases he : g = h
    · exact Or.inl (he ▸ Set.Subset.rfl)
    · exact Or.inr (M.digitCell_disjoint n he)
  | succ m hnm ih =>
    by_cases he : ∃ e : M.Digit, M.digitCell n g ⊆ M.digitCell m (M.digitJoin e h)
    · obtain ⟨e,he⟩ := he
      apply Or.inl
      rw [M.digitCell_children]
      exact he.trans (Set.subset_iUnion (fun e : M.Digit => M.digitCell m (M.digitJoin e h)) e)
    · apply Or.inr
      rw [M.digitCell_children,Set.disjoint_iUnion_right]
      exact fun e => (ih (M.digitJoin e h)).resolve_left (fun hf => he ⟨e,hf⟩)

end NilpotentActions.GradedModel
end
