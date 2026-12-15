module

public import Nilpotent.Maximal.HorizontalStep
public import Nilpotent.Maximal.Variation

/-!
# Comparison walk
-/

@[expose] public section

/-! Support and translation estimates for the comparison walk.
Condition on the earlier steps and apply the sampled density estimate to the
last step at a conjugated translation. Inversion supplies the other side. -/

noncomputable section
open Finset
open scoped Classical NNReal ContDiff
namespace NilpotentActions

section Laws
variable {G : Type*} [Group G] (P : ℕ → WalkStep G)

/-- Distribution of the product after n steps. -/
def walkLaw (n : ℕ) (x : G) : ℝ :=
  ∑ w, if walkProduct P n w = x then walkWeight P n w else 0

/-- Distribution of the relative product of two independent walks. -/
def walkKernel (n : ℕ) (x : G) : ℝ :=
  ∑ w, walkWeight P n w * walkLaw P n (walkProduct P n w * x)

theorem walkKernel_pair (n : ℕ) (x : G) :
    walkKernel P n x =
    ∑ v, ∑ w, if (walkProduct P n v)⁻¹ * walkProduct P n w = x then
      walkWeight P n v * walkWeight P n w else 0 := by
  simp only [walkKernel, walkLaw, mul_sum, mul_ite, mul_zero, inv_mul_eq_iff_eq_mul]

theorem walkKernel_nonneg (n : ℕ) (x : G) : 0 ≤ walkKernel P n x := by
  rw [walkKernel_pair]
  exact sum_nonneg fun v _ => sum_nonneg fun w _ =>
    ite_nonneg (mul_nonneg (walkWeight_nonneg P n v) (walkWeight_nonneg P n w)) le_rfl

theorem walkKernel_inv (n : ℕ) (x : G) : walkKernel P n x⁻¹ = walkKernel P n x := by
  rw [walkKernel_pair, walkKernel_pair, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [← inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, mul_comm (walkWeight P n w)]

def walkKernelSupport (n : ℕ) : Finset G :=
  univ.biUnion fun v => univ.image fun w => (walkProduct P n v)⁻¹ * walkProduct P n w

theorem walkKernel_zero_outside (n : ℕ) (x : G) (hx : x ∉ walkKernelSupport P n) :
    walkKernel P n x = 0 := by
  rw [walkKernel_pair]
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ite_eq_right ?_
  exact fun he => hx (mem_biUnion.mpr ⟨v, mem_univ _, mem_image.mpr ⟨w, mem_univ _, he⟩⟩)

theorem walkKernel_total (n : ℕ) : (∑' x, walkKernel P n x) = 1 := by
  rw [tsum_eq_sum (walkKernel_zero_outside P n)]
  simp only [walkKernel_pair]
  rw [sum_comm]
  have hm (v w) : (walkProduct P n v)⁻¹ * walkProduct P n w ∈ walkKernelSupport P n :=
    mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩
  calc
    _ = ∑ v, ∑ w, walkWeight P n v * walkWeight P n w := by
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun w _ => by simp [hm v w]
    _ = _ := by simp only [← mul_sum, walkWeight_total, mul_one]

theorem walkComparison_eq_kernel (n : ℕ) (f : G → ℂ) (g : G) :
    walkComparison P n f g = ∑' x, (walkKernel P n x : ℂ) * f (x*g) := by
  rw [tsum_eq_sum (s := walkKernelSupport P n)
    (fun x hx => by rw [walkKernel_zero_outside P n x hx,Complex.ofReal_zero,zero_mul])]
  rw [walkComparison_pairLaw, sum_comm]
  simp only [walkKernel_pair, Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := walkKernelSupport P n)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := walkKernelSupport P n)]
  refine sum_congr rfl fun w _ => ?_
  have hm : (walkProduct P n v)⁻¹ * walkProduct P n w ∈ walkKernelSupport P n :=
    mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_eq, hm,
    ite_true, mul_comm (walkWeight P n w)]

theorem walkLaw_succ (n : ℕ) (hP : ∀ g ∉ (P n).support, (P n).mass g = 0) (x : G) :
    walkLaw P (n+1) x = ∑ w, walkWeight P n w * (P n).mass (x * (walkProduct P n w)⁻¹) := by
  rw [walkLaw, walkPath_sum, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  let v := walkProduct P n w
  have he : (∑ h : ↥(P n).support, if h.val * v = x then
      (P n).mass h.val * walkWeight P n w else 0) =
      ∑ h ∈ (P n).support, if h * v = x then (P n).mass h * walkWeight P n w else 0 :=
    sum_coe_sort _ (fun h => if h*v = x then (P n).mass h * walkWeight P n w else 0)
  simp only [walkProduct_succ,walkWeight]
  rw [he]
  simp only [← eq_mul_inv_iff_mul_eq, sum_ite_eq']
  split
  · exact mul_comm _ _
  · rename_i hx
    rw [hP _ hx,mul_zero]

omit [Group G] in
/-- Finite averaging preserves a common bound for translation differences. -/
private theorem walkMixture_bound (n : ℕ) {C : ℝ} (S : Finset G)
    (a b : WalkPath P n → G → ℝ)
    (h : ∀ w, (∑ x ∈ S, |a w x - b w x|) ≤ C) :
    (∑ x ∈ S, |(∑ w, walkWeight P n w * a w x) - ∑ w, walkWeight P n w * b w x|) ≤ C := by
  calc
    _ ≤ ∑ x ∈ S, ∑ w, walkWeight P n w * |a w x - b w x| := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      exact sum_congr rfl fun w _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (walkWeight_nonneg P n w)]
    _ ≤ ∑ w, walkWeight P n w * C := by
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (walkWeight_nonneg P n w)
    _ = C := by rw [← sum_mul, walkWeight_total, one_mul]

theorem walkLaw_right (n : ℕ) (u : G) {C : ℝ}
    (hP : ∀ g ∉ (P n).support, (P n).mass g = 0)
    (hBound : ∀ (w : WalkPath P n) (S : Finset G), let v := walkProduct P n w
      (∑ h ∈ S, |(P n).mass (h*(v*u*v⁻¹)) - (P n).mass h|) ≤ C) (S : Finset G) :
    (∑ x ∈ S, |walkLaw P (n+1) (x*u) - walkLaw P (n+1) x|) ≤ C := by
  simp only [walkLaw_succ P n hP]
  refine walkMixture_bound P n S (fun w x => (P n).mass (x*u*(walkProduct P n w)⁻¹))
    (fun w x => (P n).mass (x*(walkProduct P n w)⁻¹)) ?_
  intro w
  let v := walkProduct P n w
  have hInj : Set.InjOn (fun x => x*v⁻¹) (S : Set G) := fun _ _ _ _ he => mul_right_cancel he
  have hb := hBound w (S.image (fun x => x*v⁻¹))
  dsimp only at hb
  rw [sum_image hInj] at hb
  simpa only [v, mul_assoc, inv_mul_cancel_left] using hb

theorem walkKernel_right (n : ℕ) (u : G) {C : ℝ}
    (h : ∀ S : Finset G, (∑ x ∈ S, |walkLaw P n (x*u) - walkLaw P n x|) ≤ C)
    (S : Finset G) :
    (∑ x ∈ S, |walkKernel P n (x*u) - walkKernel P n x|) ≤ C := by
  unfold walkKernel
  refine walkMixture_bound P n S (fun w x => walkLaw P n (walkProduct P n w*(x*u)))
    (fun w x => walkLaw P n (walkProduct P n w*x)) ?_
  intro w
  have hInj : Set.InjOn (fun x => walkProduct P n w*x) (S : Set G) :=
    fun _ _ _ _ he => mul_left_cancel he
  have hb := h (S.image (fun x => walkProduct P n w*x))
  rw [sum_image hInj] at hb
  simpa only [mul_assoc] using hb

theorem walkKernel_left (n : ℕ) (u : G) {C : ℝ}
    (h : ∀ S : Finset G, (∑ x ∈ S, |walkKernel P n (x*u⁻¹) - walkKernel P n x|) ≤ C)
    (S : Finset G) :
    (∑ x ∈ S, |walkKernel P n (u*x) - walkKernel P n x|) ≤ C := by
  have hb := h (S.image Inv.inv)
  rw [sum_image (inv_injective.injOn)] at hb
  simpa only [← mul_inv_rev, walkKernel_inv] using hb

end Laws

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

omit [M.ProductLaws] in
theorem walkDensity_unit :
    letI := M.finiteIndex
    0 < M.walkDensity 0 ∧ ∀ x, ‖x‖ ≤ 1 → M.walkDensity x = M.walkDensity 0 := by
  let _ := M.finiteIndex
  constructor
  · refine lt_of_le_of_ne (M.walkDensity_properties.2.2.2.1 _) (Ne.symm ?_)
    change (0 : M.Index → ℝ) ∈ Function.support M.walkDensity
    rw [M.walkDensity_properties.2.2.2.2]
    exact Metric.mem_ball_self (by norm_num)
  · intro x hx
    unfold walkDensity
    rw [ContDiffBump.normed_def, ContDiffBump.normed_def,
      M.walkBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),
      M.walkBump.one_of_mem_closedBall (Metric.mem_closedBall_self M.walkBump.rIn_pos.le)]

omit [M.ProductLaws] in
theorem walkDensity_zero :
    letI := M.finiteIndex
    ∀ x, 2 < ‖x‖ → M.walkDensity x = 0 := by
  let _ := M.finiteIndex
  intro x hx
  by_contra h
  change x ∈ Function.support M.walkDensity at h
  rw [M.walkDensity_properties.2.2.2.2,Metric.mem_ball,dist_zero_right] at h
  exact hx.not_ge h.le

omit [M.ProductLaws] in
theorem walkGrid_card_lower (j : ℕ) :
    ((2:ℝ)^j)^M.homogeneousDimension ≤ ((M.profileGrid 1 ((2:ℝ)^j)).card : ℝ) := by
  let _ := M.finiteIndex
  have ht : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  rw [profileGrid, Fintype.card_piFinset, Nat.cast_prod, homogeneousDimension, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  let x := ((2:ℝ)^j)^M.weight i
  have hx : 1 ≤ x := one_le_pow₀ ht
  have hfloor : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (zero_le_one.trans hx)
  rw [one_mul, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by change 0 ≤ ⌊x⌋+1- -⌊x⌋; omega)]
  push_cast
  have hpos : 0 ≤ (⌊x⌋:ℝ) := by exact_mod_cast (by omega : 0 ≤ ⌊x⌋)
  change x ≤ _
  dsimp only [x] at *
  linarith [Int.lt_floor_add_one (((2:ℝ)^j)^M.weight i)]

/-- Every point of the unit grid has the same positive density. Its cardinality
compensates for the mesh volume, uniformly down to j = 0. -/
theorem walkSample_mass_lower (j : ℕ) :
    M.walkDensity 0 ≤ ∑ g ∈ M.walkGrid j, M.walkSample j g := by
  let _ := M.finiteIndex
  let t := (2:ℝ)^j
  let S := M.profileGrid 1 t
  let e : (M.Index → ℤ) → M.Point ℤ := fun z => ⟨z⟩
  have ht : 0 < t := by unfold t; positivity
  have hx (z) (hz : z ∈ S) : ‖(M.scaledRealPoint t (e z)).coord‖ ≤ 1 := by
    rw [M.scaledRealPoint_coord]
    exact (M.mem_profileGrid zero_le_one ht z).mp hz
  have hs : S.image e ⊆ M.walkGrid j := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (M.mem_walkGrid j _).mpr ((hx z hz).trans (by norm_num))
  have hInj : Set.InjOn e (S : Set (M.Index → ℤ)) := fun _ _ _ _ h => congrArg Point.coord h
  have h₀ := M.walkDensity_unit.1
  calc
    _ = t^M.homogeneousDimension * ((t^M.homogeneousDimension)⁻¹ * M.walkDensity 0) :=
      (mul_inv_cancel_left₀ (by positivity) _).symm
    _ ≤ (S.card : ℝ) * ((t^M.homogeneousDimension)⁻¹ * M.walkDensity 0) :=
      mul_le_mul_of_nonneg_right (M.walkGrid_card_lower j) (by positivity)
    _ = ∑ g ∈ S.image e, M.walkSample j g := by
      rw [sum_image hInj, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun z hz =>
        congrArg (fun a => (t^M.homogeneousDimension)⁻¹ * a) (M.walkDensity_unit.2 _ (hx z hz)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => M.walkSample_nonneg j _

theorem dyadicWalkStep_zero (j : ℕ) (g : M.Point ℤ)
    (hg : g ∉ (M.dyadicWalkStep j).support) : (M.dyadicWalkStep j).mass g = 0 := by
  simp only [dyadicWalkStep, M.walkSample_zero_outside j g hg, zero_div]

theorem walkSample_right :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (j : ℕ) (u : M.Point ℤ), ‖(M.scaledRealPoint ((2:ℝ)^j) u).coord‖ ≤ 1 →
      ∀ S : Finset (M.Point ℤ), (∑ x ∈ S, |M.walkSample j (x*u)-M.walkSample j x|) ≤
        C * ‖(M.scaledRealPoint ((2:ℝ)^j) u).coord‖ := by
  let _ := M.finiteIndex
  obtain ⟨hd,hc,hm,_⟩ := M.walkDensity_properties
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨C,hC,hTr⟩ := M.sampledProbabilityProfile_bounds (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨C*L,by positivity,?_⟩
  intro j u hu S
  let t := (2:ℝ)^j
  let v := M.scaledRealPoint t u
  let f (x : M.Point ℤ) := |M.walkSample j (x*u)-M.walkSample j x|
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have h := (hTr M.walkDensity L hL M.walkDensity_zero hm ht).2 (norm_nonneg _) hu v false le_rfl
  have hSum : Summable f := by
    apply summable_of_ne_finset_zero (s := M.walkGrid j ∪ (M.walkGrid j).image (fun x => x*u⁻¹))
    intro x hx
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hx)
    have h₃ : x*u ∉ M.walkGrid j := fun hxu =>
      h₂ (mem_image.mpr ⟨x*u,hxu,mul_inv_cancel_right _ _⟩)
    simp [f, M.walkSample_zero_outside _ _ h₁, M.walkSample_zero_outside _ _ h₃]
  refine (hSum.sum_le_tsum S (fun _ _ => abs_nonneg _)).trans ?_
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,Point.coord,fun _ => rfl,fun _ => rfl⟩
  rw [← e.tsum_eq f]
  refine le_trans (le_of_eq (tsum_congr fun z => ?_)) h
  have hz : M.scaledRealPoint t (e z) = ⟨meshNode (M.profileSpacing t) 0 z⟩ := by
    exact congrArg (fun c => (⟨c⟩ : M.Point ℝ)) (M.scaledRealPoint_coord t (e z))
  change |(t^M.homogeneousDimension)⁻¹ * M.walkDensity (M.scaledRealPoint t (e z*u)).coord -
    (t^M.homogeneousDimension)⁻¹ * M.walkDensity (M.scaledRealPoint t (e z)).coord| = _
  rw [map_mul, hz, ← mul_sub, ← Real.norm_eq_abs, ← Complex.norm_real,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sub]
  rfl

private theorem walkStep_mass_window (j : ℕ) (S : Finset (M.Point ℤ)) :
    (∑ x ∈ S, |(M.dyadicWalkStep j).mass x|) ≤ 1 := by
  let P := M.dyadicWalkStep j
  have hn (x : M.Point ℤ) : 0 ≤ P.mass x :=
    div_nonneg (M.walkSample_nonneg _ _) (M.walkSample_mass_pos _).le
  have hS : (∑ x ∈ S ∩ P.support, P.mass x) = ∑ x ∈ S, P.mass x := by
    apply sum_subset inter_subset_left
    exact fun x hx h => M.dyadicWalkStep_zero j x (fun h' => h (mem_inter.mpr ⟨hx,h'⟩))
  change (∑ x ∈ S, |P.mass x|) ≤ 1
  simp only [abs_of_nonneg (hn _)]
  rw [← hS, ← P.total]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => hn _)

theorem dyadicWalkStep_right :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (j : ℕ) (u : M.Point ℤ) (S : Finset (M.Point ℤ)),
      (∑ x ∈ S, |(M.dyadicWalkStep j).mass (x*u)-(M.dyadicWalkStep j).mass x|) ≤
        C * ‖(M.scaledRealPoint ((2:ℝ)^j) u).coord‖ := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,hTr⟩ := M.walkSample_right
  have hρ := M.walkDensity_unit.1
  refine ⟨max 2 (C / M.walkDensity 0),by positivity,?_⟩
  intro j u S
  let ε := ‖(M.scaledRealPoint ((2:ℝ)^j) u).coord‖
  have hε : 0 ≤ ε := norm_nonneg _
  by_cases hu : ε ≤ 1
  · let m := ∑ h ∈ M.walkGrid j, M.walkSample j h
    have hm : 0 < m := M.walkSample_mass_pos j
    simp only [dyadicWalkStep, ← sub_div, abs_div, abs_of_pos (M.walkSample_mass_pos j), ← sum_div]
    calc
      _ ≤ (C * ε)/m := div_le_div_of_nonneg_right (hTr j u hu S) hm.le
      _ = C/m * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_left hC hρ (M.walkSample_mass_lower j)).trans (le_max_right _ _)) hε
  · let p := (M.dyadicWalkStep j).mass
    have hInj : Set.InjOn (fun x => x*u) (S : Set (M.Point ℤ)) :=
      fun _ _ _ _ h => mul_right_cancel h
    have h₁ := M.walkStep_mass_window j (S.image (fun x => x*u))
    rw [sum_image hInj] at h₁
    calc
      _ ≤ ∑ x ∈ S, (|p (x*u)| + |p x|) := sum_le_sum fun x _ => abs_sub _ _
      _ ≤ 1+1 := by rw [sum_add_distrib]; exact add_le_add h₁ (M.walkStep_mass_window j S)
      _ ≤ _ := by
        rw [show (1:ℝ)+1 = 2 by norm_num]
        exact (le_max_left _ _).trans
          (le_mul_of_one_le_right (by positivity) (le_of_not_ge hu))

theorem walkProduct_gauge :
    ∃ C ≥ (1:ℝ), ∀ (j : ℕ) (w : WalkPath M.dyadicWalkStep j),
      M.gauge (M.coefficientHom (Int.castRingHom ℝ) (walkProduct M.dyadicWalkStep j w)) ≤
        C * (2:ℝ)^j := by
  let _ := M.finiteIndex
  let L := M.coefficientHom (Int.castRingHom ℝ)
  obtain ⟨C,hC,hprod⟩ := M.gauge_product_sum
  have hList (j : ℕ) (w : WalkPath M.dyadicWalkStep j) :
      ∃ l : List (M.Point ℝ), l.prod = L (walkProduct M.dyadicWalkStep j w) ∧
        M.gaugeSum l ≤ 2*(2:ℝ)^j := by
    induction j with
    | zero =>
      refine ⟨[], ?_, ?_⟩
      · change (1 : M.Point ℝ) = L 1
        rw [map_one]
      · norm_num [gaugeSum]
    | succ j ih =>
      obtain ⟨w,h⟩ := w
      obtain ⟨l,he,hl⟩ := ih w
      have ht : 0 < (2:ℝ)^j := by positivity
      have hh : M.gauge (L h.val) ≤ 2 * (2:ℝ)^j := by
        have hs := M.gauge_le_of_coord_norm (by norm_num : (1:ℝ) ≤ 2) _
          ((M.mem_walkGrid j h.val).mp h.property)
        change M.gauge (M.dilate ((2:ℝ)^j)⁻¹ (L h.val)) ≤ 2 at hs
        rwa [M.gauge_dilate (inv_pos.mpr ht), ← div_eq_inv_mul, div_le_iff₀ ht] at hs
      refine ⟨L h.val :: l,?_,?_⟩
      · rw [List.prod_cons, he, walkProduct_succ, map_mul]
      · rw [M.gaugeSum_cons, pow_succ]
        linarith
  refine ⟨C * 2, by linarith, ?_⟩
  intro j w
  obtain ⟨l,he,hl⟩ := hList j w
  change M.gauge (L _) ≤ _
  rw [← he, mul_assoc]
  exact (hprod l).trans (mul_le_mul_of_nonneg_left hl (by linarith))

theorem walkKernel_support :
    ∃ C ≥ (1:ℝ), ∀ (j : ℕ) (x : M.Point ℤ),
      walkKernel M.dyadicWalkStep (j+1) x ≠ 0 →
      M.gauge (M.coefficientHom (Int.castRingHom ℝ) x) ≤ C * (2:ℝ)^j := by
  obtain ⟨C,hC,hprod⟩ := M.walkProduct_gauge
  have hG := M.one_le_gaugeConstant
  refine ⟨M.gaugeConstant * (4*C), one_le_mul_of_one_le_of_one_le hG (by linarith),?_⟩
  intro j x hx
  have hm : x ∈ walkKernelSupport M.dyadicWalkStep (j+1) :=
    by_contra fun h => hx (walkKernel_zero_outside _ _ _ h)
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  rw [map_mul, map_inv, mul_assoc]
  refine (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hG))
  rw [M.gauge_inv]
  refine (add_le_add (hprod _ v) (hprod _ w)).trans_eq ?_
  ring

/-- Conjugation by a point with bounded coordinates is uniformly Lipschitz
at the identity in normalized coordinates. -/
theorem walk_conjugation {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ K ≥ (0:ℝ), ∀ v u : M.Point ℝ, ‖v.coord‖ ≤ R → ‖u.coord‖ ≤ 1 →
      ‖(v*u*v⁻¹).coord‖ ≤ K * ‖u.coord‖ := by
  let _ := M.finiteIndex
  let E := (M.Index → ℝ) × (M.Index → ℝ)
  let F (p : E) := ((⟨p.1⟩ : M.Point ℝ) * (⟨p.2⟩ : M.Point ℝ)).coord
  let H (p : E) := F (F p, -p.1)
  have hF : ContDiff ℝ ∞ F := contDiff_pi.mpr M.contDiff_productCoord
  have hH : ContDiff ℝ ∞ H := hF.comp (hF.prodMk contDiff_fst.neg)
  obtain ⟨K,hK⟩ := hH.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) R) (isCompact_closedBall (0:E) R)
  refine ⟨K, K.property,?_⟩
  intro v u hv hu
  have hBall (y : M.Index → ℝ) (hy : ‖y‖ ≤ R) : (v.coord,y) ∈ Metric.closedBall (0:E) R := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hv hy
  have h := hK.dist_le_mul _ (hBall _ (hu.trans hR)) _
    (hBall 0 (by rw [norm_zero]; linarith))
  have hz : H (v.coord,0) = 0 := by
    change (v*1*v⁻¹).coord = 0
    rw [mul_one,mul_inv_cancel]
    rfl
  rw [hz,dist_zero_right,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at h
  exact h

theorem walk_scaled_norm {t s : ℝ} (ht : 0 < t) (hs : s ≤ t) (u : M.Point ℤ)
    (hu : M.gauge (M.coefficientHom (Int.castRingHom ℝ) u) ≤ s) :
    letI := M.finiteIndex
    ‖(M.scaledRealPoint t u).coord‖ ≤ s/t := by
  let _ := M.finiteIndex
  have hs₀ := (M.gauge_nonneg _).trans hu
  have hq := div_nonneg hs₀ ht.le
  have hq' := (div_le_one ht).mpr hs
  have h : M.gauge (M.scaledRealPoint t u) ≤ s/t := by
    change M.gauge (M.dilate t⁻¹ _) ≤ _
    rw [M.gauge_dilate (inv_pos.mpr ht), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hu ht.le
  refine (pi_norm_le_iff_of_nonneg hq).mpr fun i => ?_
  exact ((M.gauge_le_iff _ hq).mp h i).trans
    ((pow_le_pow_of_le_one hq hq' (M.positive i)).trans_eq (pow_one _))

theorem walkKernel_right_uniform :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {s : ℝ}, s ≤ (2:ℝ)^j → ∀ u : M.Point ℤ,
      M.gauge (M.coefficientHom (Int.castRingHom ℝ) u) ≤ s →
      ∀ S : Finset (M.Point ℤ),
        (∑ x ∈ S, |walkKernel M.dyadicWalkStep (j+1) (x*u) -
          walkKernel M.dyadicWalkStep (j+1) x|) ≤ C * (s/(2:ℝ)^j) := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,hStep⟩ := M.dyadicWalkStep_right
  obtain ⟨B,hB,hProd⟩ := M.walkProduct_gauge
  obtain ⟨K,hK,hConj⟩ := M.walk_conjugation (one_le_pow₀ hB : 1 ≤ B^d)
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro j s hs u hu
  let t := (2:ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  have hNorm := M.walk_scaled_norm ht hs u hu
  have hOne := hNorm.trans ((div_le_one ht).mpr hs)
  apply walkKernel_right
  apply walkLaw_right _ _ _ (M.dyadicWalkStep_zero j)
  intro w S
  let v := walkProduct M.dyadicWalkStep j w
  have hv : M.gauge (M.scaledRealPoint t v) ≤ B := by
    change M.gauge (M.dilate t⁻¹ _) ≤ _
    rw [M.gauge_dilate (inv_pos.mpr ht), ← div_eq_inv_mul, div_le_iff₀ ht]
    exact hProd j w
  have hconj : ‖(M.scaledRealPoint t (v*u*v⁻¹)).coord‖ ≤ K * (s/t) := by
    rw [map_mul, map_inv, map_mul]
    exact (hConj _ _ (M.coordNorm_le_of_gauge hB _ hv) hOne).trans
      (mul_le_mul_of_nonneg_left hNorm hK)
  exact (hStep j _ S).trans ((mul_le_mul_of_nonneg_left hconj hC).trans_eq (mul_assoc _ _ _).symm)

/-- The law of R R* at dyadic scale t = 2ʲ is a symmetric probability supported
in the gauge ball of radius C t. Both translation differences have ℓ¹ norm
at most C s/t when the translating element has gauge ≤ s ≤ t. -/
theorem walkTranslation :
    ∃ C ≥ (1:ℝ), ∀ (j : ℕ),
      let k := walkKernel M.dyadicWalkStep (j+1)
      (∀ x, 0 ≤ k x) ∧ Summable k ∧ (∑' x, k x) = 1 ∧ (∀ x, k x⁻¹ = k x) ∧
      (∀ x, k x ≠ 0 → M.gauge (M.coefficientHom (Int.castRingHom ℝ) x) ≤ C * (2:ℝ)^j) ∧
      ∀ {s : ℝ}, s ≤ (2:ℝ)^j → ∀ u : M.Point ℤ,
        M.gauge (M.coefficientHom (Int.castRingHom ℝ) u) ≤ s →
        Summable (fun x => |k (u*x) - k x| + |k (x*u) - k x|) ∧
        (∑' x, (|k (u*x) - k x| + |k (x*u) - k x|)) ≤ C * (s/(2:ℝ)^j) := by
  obtain ⟨B,hB,hSupport⟩ := M.walkKernel_support
  obtain ⟨D,hD,hRight⟩ := M.walkKernel_right_uniform
  refine ⟨max B (2*D),hB.trans (le_max_left _ _),?_⟩
  intro j
  refine ⟨walkKernel_nonneg _ _,summable_of_ne_finset_zero (walkKernel_zero_outside _ _),
    walkKernel_total _ _,walkKernel_inv _ _,?_,?_⟩
  · intro x hx
    exact (hSupport j x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro s hs u hu
    have hs₀ := (M.gauge_nonneg _).trans hu
    have hv : M.gauge (M.coefficientHom (Int.castRingHom ℝ) u⁻¹) ≤ s := by
      rw [map_inv, M.gauge_inv]
      exact hu
    refine ⟨summable_of_sum_le (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (c := max B (2*D) * (s/(2:ℝ)^j)) ?_,
      Real.tsum_le_of_sum_le (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_⟩
    all_goals
      intro S
      rw [sum_add_distrib]
      refine (add_le_add (walkKernel_left _ _ u (hRight j hs u⁻¹ hv) S)
        (hRight j hs u hu S)).trans ?_
      rw [← add_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hs₀ (by positivity))

end GradedModel
end NilpotentActions
end

/-! Finite kernels for the zero-mass argument. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace NilpotentActions.GradedModel

/-- A finite support window, allowed to include points with zero coefficient. -/
structure ScaleKernel {d : ℕ} (M : GradedModel d) where
  value : M.Point ℤ → ℂ
  window : Finset (M.Point ℤ)
  outside : ∀ x ∉ window, value x = 0

namespace ScaleKernel

variable {d : ℕ} {M : GradedModel d} (k l : ScaleKernel M)

def mass : ℂ := ∑' x, k.value x

def diff : ScaleKernel M where
  value x := k.value x - l.value x
  window := k.window ∪ l.window
  outside x hx := by
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hx)
    rw [k.outside _ ha, l.outside _ hb, sub_zero]

def scale (z : ℂ) : ScaleKernel M where
  value x := z * k.value x
  window := k.window
  outside x hx := by rw [k.outside x hx, mul_zero]

theorem summable : Summable k.value := summable_of_ne_finset_zero k.outside

theorem norm_summable : Summable (fun x => ‖k.value x‖) := k.summable.norm

theorem mass_diff : (k.diff l).mass = k.mass - l.mass := k.summable.tsum_sub l.summable

theorem mass_scale (z : ℂ) : (k.scale z).mass = z * k.mass :=
  tsum_mul_left

def indexed (z : M.Index → ℤ) : ℂ := k.value ⟨z⟩

theorem l1 : M.latticeL1 k.indexed (∑' x, ‖k.value x‖) := by
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩, Point.coord, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.summable_iff.mpr k.norm_summable, (e.tsum_eq (fun x => ‖k.value x‖)).le⟩

variable [M.ProductLaws]

def op : M.LatticeL2 →L[ℂ] M.LatticeL2 := M.countSampleOperator k.indexed k.l1

theorem op_apply (f : M.LatticeL2) (x : M.Point ℤ) :
    k.op f x = ∑' a, k.value a * f (a*x) := by
  let _ := M.finiteIndex
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩, Point.coord, fun _ => rfl, fun _ => rfl⟩
  let _ : Countable (M.Point ℤ) := e.symm.injective.countable
  let _ : MeasurableSpace (M.Point ℤ) := ⊤
  let _ : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let F (a : M.Point ℤ) := k.value a * f (a*x)
  have hInt : Integrable F Measure.count := integrable_count_iff.mpr
    (summable_of_ne_finset_zero (s := k.window) fun a ha => by simp [F, k.outside a ha])
  change (∫ a, F a ∂Measure.count) = _
  rw [integral_countable hInt]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, F]

theorem op_norm : ‖k.op‖ ≤ ∑' x, ‖k.value x‖ := M.countSampleOperator_norm _ k.l1

theorem op_diff : (k.diff l).op = k.op - l.op :=
  (M.countSampleOperator_sub _ _ k.l1 l.l1 (k.diff l).l1).symm

theorem op_scale (z : ℂ) : (k.scale z).op = z • k.op := by
  ext f x
  simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    op_apply, scale, mul_assoc, tsum_mul_left]

/-- L¹ bounds on arbitrary finite windows and first differences under left
translation. The translation factor L may grow with the denominator. -/
structure Bounds (t R A L : ℝ) : Prop where
  radius : ∀ x, k.value x ≠ 0 →
    M.gauge (M.coefficientHom (Int.castRingHom ℝ) x) ≤ R*t
  size : ∀ S : Finset (M.Point ℤ), (∑ x ∈ S, ‖k.value x‖) ≤ A
  shift : ∀ {s : ℝ}, s ≤ t → ∀ u : M.Point ℤ,
    M.gauge (M.coefficientHom (Int.castRingHom ℝ) u) ≤ s →
    ∀ S : Finset (M.Point ℤ), (∑ x ∈ S, ‖k.value (u*x) - k.value x‖) ≤ L * (s/t)

variable {k l} {t s R A B L N : ℝ}

theorem Bounds.op_norm (h : k.Bounds t R A L) : ‖k.op‖ ≤ A :=
  k.op_norm.trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) h.size)

theorem Bounds.mono (h : k.Bounds t R A L) (ht : 0 < t) {R' A' L' : ℝ}
    (hR : R ≤ R') (hA : A ≤ A') (hL : L ≤ L') : k.Bounds t R' A' L' where
  radius x hx := (h.radius x hx).trans (mul_le_mul_of_nonneg_right hR ht.le)
  size S := (h.size S).trans hA
  shift hs u hu S := (h.shift hs u hu S).trans
    (mul_le_mul_of_nonneg_right hL (div_nonneg ((M.gauge_nonneg _).trans hu) ht.le))

theorem Bounds.diff (hk : k.Bounds t R A L) (hl : l.Bounds t R B N) :
    (k.diff l).Bounds t R (A+B) (L+N) where
  radius x hx := by
    by_cases he : k.value x = 0
    · exact hl.radius x (fun h => hx (by simp [ScaleKernel.diff,he,h]))
    · exact hk.radius x he
  size S := by
    refine (sum_le_sum (s := S) (fun x _ => norm_sub_le (k.value x) (l.value x))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hk.size S) (hl.size S)
  shift hs u hu S := by
    rw [add_mul]
    refine le_trans ?_ (add_le_add (hk.shift hs u hu S) (hl.shift hs u hu S))
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    simp only [ScaleKernel.diff, sub_sub_sub_comm (k.value (u*x)) (l.value (u*x))]
    exact norm_sub_le _ _

theorem Bounds.scale (hk : k.Bounds t R A L) (z : ℂ) :
    (k.scale z).Bounds t R (‖z‖*A) (‖z‖*L) where
  radius x hx := hk.radius x (fun h => hx (by simp [ScaleKernel.scale,h]))
  size S := by
    simp only [ScaleKernel.scale,norm_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hk.size S) (norm_nonneg _)
  shift hs u hu S := by
    simp only [ScaleKernel.scale,← mul_sub,norm_mul,← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk.shift hs u hu S) (norm_nonneg _)

theorem Bounds.shift_all (hk : k.Bounds t R A L) (ht : 0 < t) (hL : 2*A ≤ L)
    (u : M.Point ℤ) (hu : M.gauge (M.coefficientHom (Int.castRingHom ℝ) u) ≤ s)
    (S : Finset (M.Point ℤ)) : (∑ x ∈ S, ‖k.value (u*x) - k.value x‖) ≤ L * (s/t) := by
  rcases le_or_gt s t with hs | hs
  · exact hk.shift hs u hu S
  have hInj : Set.InjOn (fun x => u*x) (S : Set (M.Point ℤ)) :=
    fun _ _ _ _ he => mul_left_cancel he
  have h := hk.size (S.image (fun x => u*x))
  rw [sum_image hInj] at h
  have hA : 0 ≤ A := by simpa using hk.size ∅
  refine (sum_le_sum fun x _ => norm_sub_le (k.value (u*x)) (k.value x)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add h (hk.size S)).trans ?_
  rw [← two_mul]
  exact hL.trans (le_mul_of_one_le_right (by linarith) ((one_le_div ht).mpr hs.le))

end ScaleKernel

namespace ScaleKernel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {k l : ScaleKernel M}
  {t s R A B L N : ℝ}

theorem convolution_adjoint_zero (h : k.mass = 0) (l : ScaleKernel M) (g : M.Point ℤ) :
    M.indexedSampleConvolution k.indexed (M.indexedSampleAdjoint l.indexed) g =
    ∑ a ∈ k.window, k.value a * star (l.value (a*g⁻¹) - l.value g⁻¹) := by
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,Point.coord,fun _ => rfl,fun _ => rfl⟩
  let F (a : M.Point ℤ) := k.value a * star (l.value (a*g⁻¹))
  have hs : (∑ a ∈ k.window, k.value a) = 0 := (tsum_eq_sum k.outside).symm.trans h
  calc
    _ = ∑' z, F (e z) := by
      refine tsum_congr fun z => ?_
      change k.value (e z) * star (l.value ((g*(e z)⁻¹)⁻¹)) = _
      rw [mul_inv_rev,inv_inv]
    _ = ∑ a ∈ k.window, F a := by
      rw [e.tsum_eq F]
      exact tsum_eq_sum fun a ha => by simp only [F, k.outside a ha, zero_mul]
    _ = _ := by
      simp only [star_sub, mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero, F]

theorem Bounds.cross_l1 (hk : k.Bounds s R A L) (hl : l.Bounds t R B N)
    (hzero : k.mass = 0) (ht : 0 < t) (hR : 0 ≤ R) (hs : 0 ≤ s) (hN : 2*B ≤ N) :
    M.latticeL1 (fun z => M.indexedSampleConvolution k.indexed (M.indexedSampleAdjoint l.indexed) ⟨z⟩)
      (A * (N * (R*s/t))) := by
  let p (z : M.Index → ℤ) := (⟨z⟩ : M.Point ℤ)⁻¹
  let F (a : M.Point ℤ) (z : M.Index → ℤ) :=
    k.value a * star (l.value (a*p z) - l.value (p z))
  let D := N * (R*s/t)
  have hB : 0 ≤ B := by simpa using hl.size ∅
  have hD : 0 ≤ D := mul_nonneg (by linarith) (div_nonneg (mul_nonneg hR hs) ht.le)
  have hOne (a : M.Point ℤ) (_ : a ∈ k.window) :
      M.latticeL1 (F a) (‖k.value a‖ * D) := by
    have hBound (S : Finset (M.Index → ℤ)) :
        (∑ z ∈ S, ‖F a z‖) ≤ ‖k.value a‖ * D := by
      by_cases ha : k.value a = 0
      · simp [F,ha]
      have hinj : Set.InjOn p (S : Set (M.Index → ℤ)) :=
        fun _ _ _ _ he => congrArg Point.coord (inv_injective he)
      have h := hl.shift_all ht hN a (hk.radius a ha) (S.image p)
      rw [sum_image hinj] at h
      simp only [F, norm_mul, norm_star, ← mul_sum]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hBound,
      Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hBound⟩
  simp only [convolution_adjoint_zero hzero]
  refine M.latticeL1_mono (M.latticeL1_sum k.window F (fun a => ‖k.value a‖*D) hOne) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hk.size _) hD

theorem Bounds.cross_norm (hk : k.Bounds s R A L) (hl : l.Bounds t R B N)
    (hzero : k.mass = 0) (ht : 0 < t) (hR : 0 ≤ R) (hs : 0 ≤ s) (hN : 2*B ≤ N) :
    ‖k.op ∘L l.op.adjoint‖ ≤ A * (N * (R*s/t)) := by
  have h := hk.cross_l1 hl hzero ht hR hs hN
  unfold op
  rw [M.countSampleOperator_adjoint, M.countSampleOperator_comp]
  exact M.countSampleOperator_norm _ h

end ScaleKernel

end NilpotentActions.GradedModel
end

/-! Uniform bounds for the two families of sampled kernels. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def comparisonKernel (j : ℕ) : ScaleKernel M where
  value x := walkKernel M.dyadicWalkStep (j+1) x
  window := walkKernelSupport M.dyadicWalkStep (j+1)
  outside x hx := by rw [walkKernel_zero_outside _ _ x hx, Complex.ofReal_zero]

theorem comparisonKernel_mass (j : ℕ) : (M.comparisonKernel j).mass = 1 := by
  unfold ScaleKernel.mass
  simp only [comparisonKernel, ← Complex.ofReal_tsum, walkKernel_total, Complex.ofReal_one]

theorem comparisonKernel_apply (j : ℕ) (f : M.LatticeL2) (g : M.Point ℤ) :
    (M.comparisonKernel j).op f g = walkComparison M.dyadicWalkStep (j+1) f g := by
  rw [ScaleKernel.op_apply, walkComparison_eq_kernel]
  rfl

theorem comparisonKernel_bounds :
    ∃ C ≥ (1:ℝ), ∀ j : ℕ, (M.comparisonKernel j).Bounds ((2:ℝ)^j) C 1 C := by
  obtain ⟨C,hC,hK⟩ := M.walkTranslation
  refine ⟨C,hC,?_⟩
  intro j
  obtain ⟨hp,hs,hm,_,hr,hTr⟩ := hK j
  constructor
  · exact fun x hx => hr x fun h => hx (by simp [comparisonKernel, h])
  · intro S
    simp only [comparisonKernel, Complex.norm_real, Real.norm_of_nonneg (hp _)]
    exact (hs.sum_le_tsum S (fun x _ => hp x)).trans_eq hm
  · intro s hs u hu S
    obtain ⟨ha,hb⟩ := hTr hs u hu
    refine le_trans ?_ ((ha.sum_le_tsum S (fun _ _ =>
      add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hb)
    refine sum_le_sum fun x _ => ?_
    simp only [comparisonKernel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)

omit [M.ProductLaws] in
theorem meshIndices_include {R t : ℝ} (_hR : 1 ≤ R) (ht : 0 < t)
    (z : M.Index → ℤ) :
    letI := M.finiteIndex
    ‖meshNode (M.profileSpacing t) 0 z‖ ≤ R → z ∈ meshIndices (M.profileSpacing t) 0 R := by
  let _ := M.finiteIndex
  intro hz
  apply (mem_meshIndices (fun i => inv_pos.mpr (pow_pos ht (M.weight i)))).mpr
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp
    ((norm_le_pi_norm (meshNode (M.profileSpacing t) 0 z) i).trans hz :
      |meshNode (M.profileSpacing t) 0 z i| ≤ R)
  exact ⟨(show -(R+1) ≤ -R by linarith).trans hl,hu⟩

/-- Use the mesh window, which contains the whole sampled support. -/
def smoothScale {R : ℝ} (hR : 1 ≤ R) (F : (M.Index → ℝ) → ℝ)
    (hF : letI := M.finiteIndex; ∀ x, R < ‖x‖ → F x = 0) (j : ℕ) : ScaleKernel M := by
  letI := M.finiteIndex
  let t := (2:ℝ)^j
  refine {
    value := fun x => M.sampledProfile t (fun y => (F y : ℂ)) (fun _ => 1) x.coord
    window := (meshIndices (M.profileSpacing t) 0 R).image (fun z => (⟨z⟩ : M.Point ℤ))
    outside := ?_ }
  intro x hx
  have hz : R < ‖meshNode (M.profileSpacing t) 0 x.coord‖ := by
    by_contra! h
    exact hx (mem_image.mpr ⟨x.coord,
      M.meshIndices_include hR (by unfold t; positivity) _ h,rfl⟩)
  simp [sampledProfile,hF _ hz]

omit [M.ProductLaws] in
theorem smoothScale_mass {R : ℝ} (hR : 1 ≤ R) (F : (M.Index → ℝ) → ℝ)
    (hF : letI := M.finiteIndex; ∀ x, R < ‖x‖ → F x = 0) (j : ℕ) :
    letI := M.finiteIndex
    (M.smoothScale hR F hF j).mass =
      ∑ z ∈ meshIndices (M.profileSpacing ((2:ℝ)^j)) 0 R,
        M.sampledProfile ((2:ℝ)^j) (fun y => (F y : ℂ)) (fun _ => 1) z := by
  let _ := M.finiteIndex
  let k := M.smoothScale hR F hF j
  rw [ScaleKernel.mass,tsum_eq_sum k.outside]
  let S := meshIndices (M.profileSpacing ((2:ℝ)^j)) 0 R
  have hinj : Set.InjOn (fun z => (⟨z⟩ : M.Point ℤ)) (S : Set (M.Index → ℤ)) :=
    fun _ _ _ _ h => congrArg Point.coord h
  exact sum_image (f := k.value) hinj

omit [M.ProductLaws] in
theorem smoothScale_size {R : ℝ} (hR : 1 ≤ R) (F : (M.Index → ℝ) → ℝ)
    (hF : letI := M.finiteIndex; ∀ x, R < ‖x‖ → F x = 0) (h₀ : ∀ x, 0 ≤ F x) (j : ℕ)
    (S : Finset (M.Point ℤ)) : let k := M.smoothScale hR F hF j
    (∑ x ∈ S, ‖k.value x‖) ≤ 1 + ‖1-k.mass‖ := by
  intro k
  have hpoint (x : M.Point ℤ) : ‖k.value x‖ = (k.value x).re := by
    let t := (2:ℝ)^j
    let a := (t^M.homogeneousDimension)⁻¹ * F (meshNode (M.profileSpacing t) 0 x.coord)
    have ha : 0 ≤ a := mul_nonneg (by unfold t; positivity) (h₀ _)
    have he : k.value x = (a : ℂ) := by
      simp only [k,smoothScale,sampledProfile,a,t,Complex.ofReal_mul,Complex.ofReal_inv,
        Complex.ofReal_pow,mul_one]
    rw [he,Complex.norm_real,Real.norm_of_nonneg ha,Complex.ofReal_re]
  refine (k.norm_summable.sum_le_tsum S (fun x _ => norm_nonneg _)).trans ?_
  rw [tsum_eq_sum (s := k.window) (fun x hx => by rw [k.outside x hx, norm_zero])]
  simp only [hpoint, ← Complex.re_sum]
  have he : k.mass = ∑ x ∈ k.window, k.value x := tsum_eq_sum k.outside
  rw [← he]
  refine (Complex.re_le_norm _).trans ?_
  have h := norm_le_norm_sub_add k.mass 1
  rw [norm_sub_rev,norm_one,add_comm] at h
  exact h

theorem smoothScale_bounds {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ D ≥ 0, ∀ (F : (M.Index → ℝ) → ℝ) (L : ℝ≥0), LipschitzWith L F →
      ∀ (hF : ∀ x, R < ‖x‖ → F x = 0), (∀ x, 0 ≤ F x) → (∫ x, F x) = 1 →
      ∀ j : ℕ, let k := M.smoothScale hR F hF j
      ‖1-k.mass‖ ≤ D*L/(2:ℝ)^j ∧ k.Bounds ((2:ℝ)^j) R (1 + ‖1-k.mass‖) (D*L) := by
  let _ := M.finiteIndex
  obtain ⟨D,hD,hTr⟩ := M.sampledProbabilityProfile_bounds hR
  refine ⟨D,hD,?_⟩
  intro F L hL hF h₀ hm j k
  let t := (2:ℝ)^j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨hMass,hT⟩ := hTr F L hL hF hm ht
  refine ⟨by unfold k; rw [M.smoothScale_mass]; exact hMass, ?_⟩
  constructor
  · intro x hx
    have h : ‖(M.scaledRealPoint t x).coord‖ ≤ R := by
      rw [M.scaledRealPoint_coord]
      by_contra! h
      apply hx
      simp [k,smoothScale,sampledProfile,hF _ h,t]
    have hg := M.gauge_le_of_coord_norm hR _ h
    change M.gauge (M.dilate t⁻¹ _) ≤ _ at hg
    rwa [M.gauge_dilate (inv_pos.mpr ht₀), ← div_eq_inv_mul, div_le_iff₀ ht₀] at hg
  · exact M.smoothScale_size hR F hF h₀ j
  · intro s hs u hu S
    let v := M.scaledRealPoint t u
    let f (x : M.Point ℤ) := ‖k.value (u*x)-k.value x‖
    have hNorm := M.walk_scaled_norm ht₀ hs u hu
    have h := hT (div_nonneg ((M.gauge_nonneg _).trans hu) ht₀.le)
      ((div_le_one ht₀).mpr hs) v true hNorm
    have hSum : Summable f :=
      ((k.summable.comp_injective (show Function.Injective (fun x => u*x) from
        fun _ _ h => mul_left_cancel h)).sub k.summable).norm
    refine (hSum.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans ?_
    let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,Point.coord,fun _ => rfl,fun _ => rfl⟩
    rw [← e.tsum_eq f]
    refine le_trans (le_of_eq (tsum_congr fun z => ?_)) h
    have hz : M.scaledRealPoint t (e z) = ⟨meshNode (M.profileSpacing t) 0 z⟩ :=
      congrArg (fun c => (⟨c⟩ : M.Point ℝ)) (M.scaledRealPoint_coord t (e z))
    have he (x : M.Point ℤ) : k.value x = ((t:ℂ)^M.homogeneousDimension)⁻¹ *
        (F (M.scaledRealPoint t x).coord : ℂ) := by
      rw [M.scaledRealPoint_coord]
      simp only [k,smoothScale,sampledProfile,t,mul_one]
    unfold f
    rw [he,he, map_mul,hz,← mul_sub]
    rfl

variable {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

def profileScale (q : ℕ) (hq : 1 ≤ q) (j : ℕ) : ScaleKernel M :=
  M.smoothScale hR (M.horizontalSmoothProfile ψ ρ q) ((hReg q hq).2.2.2.2.2.1) j

theorem profileScale_apply (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (f : M.LatticeL2) (x : M.Point ℤ) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    (M.profileScale hR hReg q hq j).op f x =
      leftSample Measure.count (fun a : M.Point ℤ => M.sampledProfile ((2:ℝ)^j)
        (M.horizontalProfile ψ (fun y => (M.dilatedProfile q ρ y : ℂ))) (fun _ => 1) a.coord) f x := by
  let _ : MeasurableSpace (M.Point ℤ) := ⊤
  have he := funext (hReg q hq).1
  rw [he]
  rfl

theorem profileScale_bounds :
    ∃ D ≥ (0:ℝ), ∀ (q : ℕ) (hq : 1 ≤ q) (j : ℕ), let k := M.profileScale hR hReg q hq j
      let L := D * (q:ℝ)^(M.homogeneousDimension+d)
      ‖1-k.mass‖ ≤ L/(2:ℝ)^j ∧ k.Bounds ((2:ℝ)^j) R (1 + ‖1-k.mass‖) L := by
  let _ := M.finiteIndex
  obtain ⟨D,hD,h⟩ := M.smoothScale_bounds hR
  refine ⟨D*K,by positivity,?_⟩
  intro q hq j
  obtain ⟨_,_,hL,h₀,_,hF,hm⟩ := hReg q hq
  have hb := h _ _ hL hF h₀ hm j
  simpa only [profileScale, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,mul_assoc] using hb

theorem profileScale_difference (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ) (ht : C * (Q:ℝ)^C ≤ (2:ℝ)^j) :
    ‖(M.profileScale hR hReg (2*Q) (by omega) j).op -
       (M.profileScale hR hReg Q (by omega) j).op‖ ≤ C * (Q:ℝ)^(-c) := by
  let _ : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨T,A,U,V,_,_,hU,hV,hE⟩ := hScale hQ ht
  have hU' : (M.profileScale hR hReg Q (by omega) j).op = U := by
    ext f x
    exact (M.profileScale_apply hR hReg Q (by omega) j f x).trans (hU f x).symm
  have hV' : (M.profileScale hR hReg (2*Q) (by omega) j).op = V := by
    ext f x
    exact (M.profileScale_apply hR hReg (2*Q) (by omega) j f x).trans (hV f x).symm
  rw [hU',hV']
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans hE

/-- In the first case subtract the walk. In the second subtract the lower profile. -/
def profileDifference (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool) (j : ℕ) : ScaleKernel M :=
  (M.profileScale hR hReg (2*Q) (by omega) j).diff
    (if band then M.profileScale hR hReg Q (by omega) j else M.comparisonKernel j)

def centerScale (j : ℕ) (k : ScaleKernel M) : ScaleKernel M :=
  k.diff ((M.comparisonKernel j).scale k.mass)

theorem centerScale_mass (j : ℕ) (k : ScaleKernel M) :
    (M.centerScale j k).mass = 0 := by
  rw [centerScale,ScaleKernel.mass_diff,ScaleKernel.mass_scale,
    M.comparisonKernel_mass,mul_one,sub_self]

theorem centerScale_op (j : ℕ) (k : ScaleKernel M) :
    (M.centerScale j k).op = k.op - k.mass • (M.comparisonKernel j).op := by
  rw [centerScale, ScaleKernel.op_diff, ScaleKernel.op_scale]

def profileGain (Q : ℕ) (c₀ : ℝ) (band : Bool) : ℝ :=
  if band then (Q:ℝ)^(-c₀) else 1

theorem profileGain_bounds {Q : ℕ} (hQ : 2 ≤ Q) {c₀ : ℝ} (hc₀ : 0 < c₀) (band : Bool) :
    0 < (Q:ℝ)^(-c₀) ∧ (Q:ℝ)^(-c₀) ≤ profileGain Q c₀ band ∧ profileGain Q c₀ band ≤ 1 := by
  have hQ₁ : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ₁) (-c₀)
  have h := Real.rpow_le_rpow_of_exponent_le hQ₁ (neg_nonpos.mpr hc₀.le)
  rw [Real.rpow_zero] at h
  cases band <;> simp [profileGain,h,hp]

end NilpotentActions.GradedModel
end

/-! Choosing the polynomial cutoff and summing dyadic tails. -/

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

theorem dyadic_cutoff {A C c : ℝ} (p : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ Q : ℝ, 1 ≤ Q →
      C * Q^C ≤ (2*Q)^D ∧ A * Q^p / (2*Q)^D ≤ Q^(-c) := by
  obtain ⟨D,hD⟩ := exists_nat_ge (max 1 (max (max A C) (p+c)))
  have hD₀ := (le_max_left _ _).trans hD
  have hD₁ := (le_max_right _ _).trans hD
  have hD₂ := (le_max_left _ _).trans hD₁
  have hA' := (le_max_left _ _).trans hD₂
  have hC' := (le_max_right _ _).trans hD₂
  have hp' := (le_max_right _ _).trans hD₁
  have hDpow : (D:ℝ) ≤ (2:ℝ)^D := by exact_mod_cast D.lt_two_pow_self.le
  refine ⟨D,by exact_mod_cast hD₀,?_⟩
  intro Q hQ
  have hQpos := zero_lt_one.trans_le hQ
  rw [mul_pow]
  constructor
  · have hq' := Real.rpow_le_rpow_of_exponent_le hQ hC'
    rw [Real.rpow_natCast] at hq'
    exact mul_le_mul (hC'.trans hDpow) hq' (by positivity) (by positivity)
  · have hq' : Q^p * Q^c ≤ Q^D := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hQpos, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ hp'
    rw [Real.rpow_neg hQpos.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, mul_assoc]
    exact mul_le_mul (hA'.trans hDpow) hq' (by positivity) (by positivity)

theorem dyadic_mass_tail {D A b : ℝ} (hD : 0 < D) (hA : 0 ≤ A) (h : A/D ≤ b)
    (T : Finset ℕ) (hT : ∀ j ∈ T, D ≤ (2:ℝ)^j)
    (f : ℕ → ℝ) (hf : ∀ j ∈ T, f j ≤ A/(2:ℝ)^j) :
    (∑ j ∈ T, f j) ≤ 2*b := by
  have hb := (div_nonneg hA hD.le).trans h
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; positivity
  let i := T.min' hne
  let g (j : ℕ) := j-i
  have hmin (j) (hj : j ∈ T) : i ≤ j := min'_le T j hj
  have hg : Set.InjOn g (T : Set ℕ) := by
    intro j hj k hk he
    have := hmin j hj
    have := hmin k hk
    unfold g at he
    omega
  have hstep : A/(2:ℝ)^i ≤ b :=
    (div_le_div_of_nonneg_left hA hD (hT i (min'_mem _ _))).trans h
  calc
    _ ≤ ∑ j ∈ T, b * (1/2:ℝ)^(g j) := by
      refine sum_le_sum fun j hj => (hf j hj).trans ?_
      have hj' : (2:ℝ)^j = (2:ℝ)^i * (2:ℝ)^(g j) := by
        rw [← pow_add, show i + g j = j from Nat.add_sub_of_le (hmin j hj)]
      rw [hj', ← div_div, one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hstep (by positivity)
    _ = b * ∑ k ∈ T.image g, (1/2:ℝ)^k := by rw [sum_image hg, mul_sum]
    _ ≤ b * 2 := mul_le_mul_of_nonneg_left
      ((summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two) hb
    _ = _ := mul_comm _ _

end NilpotentActions.GradedModel
end

/-! Remove the mass from each of the two profile differences and
compare a smaller scale with a larger scale. -/

noncomputable section
open Finset
open scoped Classical NNReal InnerProductSpace

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C c₀ : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

private theorem centerScale_estimate (j : ℕ) (f g : ScaleKernel M) {S L A b : ℝ}
    (hL : 0 ≤ L) (hb : b ≤ 1) (hSmall : 2*L/(2:ℝ)^j ≤ b)
    (hJ : (M.comparisonKernel j).Bounds ((2:ℝ)^j) S 1 L)
    (hf : f.Bounds ((2:ℝ)^j) S 2 L) (hg : g.Bounds ((2:ℝ)^j) S 2 L)
    (hmf : ‖1-f.mass‖ ≤ L/(2:ℝ)^j) (hmg : ‖1-g.mass‖ ≤ L/(2:ℝ)^j)
    (hU : ‖f.op-g.op‖ ≤ A*b) :
    let U := f.diff g
    ‖U.mass‖ ≤ 2*L/(2:ℝ)^j ∧ (M.centerScale j U).Bounds ((2:ℝ)^j) S 5 (3*L) ∧
      ‖(M.centerScale j U).op‖ ≤ (A+1)*b := by
  intro U
  have ht : 0 < (2:ℝ)^j := by positivity
  have hmass : ‖U.mass‖ ≤ 2*L/(2:ℝ)^j := by
    rw [show U = f.diff g by rfl, ScaleKernel.mass_diff,
      show f.mass-g.mass = (1-g.mass)-(1-f.mass) by ring]
    exact (norm_sub_le_of_le hmg hmf).trans_eq (by ring)
  have hm := hmass.trans hSmall
  have hm₁ := hm.trans hb
  refine ⟨hmass,?_,?_⟩
  · have hK := hJ.scale U.mass
    have hK' := hK.mono ht le_rfl ((mul_one _).le.trans hm₁)
      (mul_le_of_le_one_left hL hm₁)
    exact ((hf.diff hg).diff hK').mono ht le_rfl (by norm_num) (by linarith)
  · rw [centerScale_op]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_mul, one_mul]
    exact add_le_add (by rw [show U = f.diff g by rfl, ScaleKernel.op_diff]; exact hU)
      ((mul_le_of_le_one_right (norm_nonneg _) hJ.op_norm).trans hm)

set_option maxHeartbeats 1000000 in
theorem centeredProfileScales (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ S ≥ (1:ℝ), ∃ A ≥ (4:ℝ), ∃ D : ℕ, 1 ≤ D ∧
      ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool),
      let L := A * (Q:ℝ)^(M.homogeneousDimension+d)
      let b := profileGain Q c₀ band
      2*L / (2*(Q:ℝ))^D ≤ (Q:ℝ)^(-c₀) ∧
      ∀ j : ℕ, (2*(Q:ℝ))^D ≤ (2:ℝ)^j →
        let U := M.profileDifference hR hReg Q hQ band j
        ‖U.mass‖ ≤ 2*L/(2:ℝ)^j ∧ (M.centerScale j U).Bounds ((2:ℝ)^j) S 5 (3*L) ∧
          ‖(M.centerScale j U).op‖ ≤ (C+5)*b := by
  obtain ⟨W,hW,hWalk⟩ := M.comparisonKernel_bounds
  obtain ⟨H,hH,hProfile⟩ := M.profileScale_bounds hR hReg
  let p := M.homogeneousDimension+d
  let S := max R W
  let A := max 4 (max W (H * (2:ℝ)^p))
  have hA : 4 ≤ A := le_max_left _ _
  have hWA : W ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hHA : H*(2:ℝ)^p ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,hD,hCut⟩ := dyadic_cutoff (A := 2*A) (C := C) (c := c₀) p
  refine ⟨S,hR.trans (le_max_left _ _),A,hA,D,hD,?_⟩
  intro Q hQ band L b
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQpos := zero_lt_one.trans_le hQ₁
  have hA₀ : 0 ≤ A := by linarith
  have hAL : A ≤ L := le_mul_of_one_le_right hA₀ (one_le_pow₀ hQ₁)
  have hL := hA₀.trans hAL
  obtain ⟨hcut,hdecay⟩ := hCut Q hQ₁
  have hdec : 2*L / (2*(Q:ℝ))^D ≤ (Q:ℝ)^(-c₀) := by
    unfold L
    rw [← mul_assoc]
    exact hdecay
  refine ⟨hdec,?_⟩
  intro j ht
  have ht₀ : 0 < (2:ℝ)^j := by positivity
  obtain ⟨_,hgain,hb⟩ := profileGain_bounds hQ hc₀ band
  have hSmall : 2*L/(2:ℝ)^j ≤ b :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans (hdec.trans hgain)
  have hL₁ : L/(2:ℝ)^j ≤ 1 :=
    (div_le_div_of_nonneg_right (show L ≤ 2*L by linarith) ht₀.le).trans (hSmall.trans hb)
  have hJ : (M.comparisonKernel j).Bounds ((2:ℝ)^j) S 1 L :=
    (hWalk j).mono ht₀ (le_max_right _ _) le_rfl (hWA.trans hAL)
  have hP (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 2*Q) :
      let k := M.profileScale hR hReg q hq j
      ‖1-k.mass‖ ≤ L/(2:ℝ)^j ∧ k.Bounds ((2:ℝ)^j) S 2 L := by
    intro k
    have hu : H*(q:ℝ)^p ≤ L := by
      calc
        _ ≤ H*(2*(Q:ℝ))^p := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq') p) hH
        _ = H*(2:ℝ)^p * (Q:ℝ)^p := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hHA (by positivity)
    obtain ⟨hm,hb⟩ := hProfile q hq j
    have hm' := hm.trans (div_le_div_of_nonneg_right hu ht₀.le)
    exact ⟨hm',hb.mono ht₀ (le_max_left _ _) (by linarith [hm'.trans hL₁]) hu⟩
  obtain ⟨hMf,hf⟩ := hP (2*Q) (by omega) le_rfl
  let f := M.profileScale hR hReg (2*Q) (by omega) j
  let g := if band then M.profileScale hR hReg Q (by omega) j else M.comparisonKernel j
  have hG : ‖1-g.mass‖ ≤ L/(2:ℝ)^j ∧ g.Bounds ((2:ℝ)^j) S 2 L := by
    unfold g
    split
    · exact hP Q (by omega) (by omega)
    · rw [M.comparisonKernel_mass, sub_self, norm_zero]
      exact ⟨div_nonneg hL ht₀.le, hJ.mono ht₀ le_rfl (by norm_num) le_rfl⟩
  have hFG : ‖f.op - g.op‖ ≤ (C+4)*b := by
    unfold g b profileGain
    split
    · refine (M.profileScale_difference hR hReg hScale Q hQ j (hcut.trans ht)).trans ?_
      exact mul_le_mul (by linarith)
        (Real.rpow_le_rpow_of_exponent_le hQ₁ (neg_le_neg hle)) (by positivity) (by linarith)
    · rw [mul_one]
      exact (norm_sub_le_of_le hf.op_norm hJ.op_norm).trans (by linarith)
  have hc := M.centerScale_estimate j f g hL hb hSmall hJ hf hG.2 hMf hG.1 hFG
  rw [show C + 4 + 1 = C + 5 by ring] at hc
  exact hc

/- Both profile differences on a common finite set of dyadic scales.
The exponent of Q in the second bound is the homogeneous dimension plus d. -/
set_option maxHeartbeats 1000000 in
theorem zeroMeanTT_finite (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ E ≥ (1:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        let U := M.profileDifference hR hReg Q hQ band
        let W := fun j => M.centerScale j (U j)
        let b := profileGain Q c₀ band
        (∑ j ∈ T, ‖(U j).mass‖) ≤ 2 * (Q:ℝ)^(-c₀) ∧
        (∀ j ∈ T, (W j).mass = 0) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≤ j →
          ‖(W i).op ∘L (W j).op.adjoint‖ ≤
            E * min (b^2) ((Q:ℝ)^(M.homogeneousDimension+d) * ((2:ℝ)^i/(2:ℝ)^j)) := by
  obtain ⟨S,hS,A,hA,D,hD,h⟩ := M.centeredProfileScales hR hReg hScale hC hc₀ hle
  let E := max ((C+5)^2) (15*A*S)
  have he₁ : (C+5)^2 ≤ E := le_max_left _ _
  have he₂ : 15*A*S ≤ E := le_max_right _ _
  have hE : 1 ≤ E := (one_le_pow₀ (show 1 ≤ C+5 by linarith)).trans he₁
  refine ⟨D,hD,E,hE,?_⟩
  intro Q hQ band T hT U W b
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQpos := zero_lt_one.trans_le hQ₁
  let L := A * (Q:ℝ)^(M.homogeneousDimension+d)
  have hL : 4 ≤ L := hA.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hQ₁))
  obtain ⟨hdec,hsc⟩ := h Q hQ band
  refine ⟨dyadic_mass_tail (by positivity) (show 0 ≤ 2*L by linarith) hdec T hT _
      (fun j hj => (hsc j (hT j hj)).1),
    fun j _ => M.centerScale_mass j (U j),?_⟩
  intro i hi j hj _
  obtain ⟨_,hiB,hiN⟩ := hsc i (hT i hi)
  obtain ⟨_,hjB,hjN⟩ := hsc j (hT j hj)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hE)]
  apply le_min
  · calc
      _ ≤ ‖(W i).op‖*‖(W j).op.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((C+5)*b) * ((C+5)*b) := mul_le_mul hiN
        ((ContinuousLinearMap.adjoint.norm_map (W j).op).trans_le hjN)
        (norm_nonneg _) ((norm_nonneg _).trans hiN)
      _ = (C+5)^2*b^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he₁ (sq_nonneg _)
  · calc
      _ ≤ 5 * (3*L * (S*(2:ℝ)^i/(2:ℝ)^j)) := hiB.cross_norm hjB (M.centerScale_mass i (U i))
        (by positivity) (by linarith) (by positivity) (by linarith)
      _ = 15*A*S * ((Q:ℝ)^(M.homogeneousDimension+d)*((2:ℝ)^i/(2:ℝ)^j)) := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he₂ (by positivity)

/-- On the full dyadic tail, the discarded masses are absolutely summable and the
centered operators satisfy the two-scale estimate for both choices of U. -/
theorem zeroMeanTT (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ E ≥ (1:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool),
      let U := M.profileDifference hR hReg Q hQ band
      let W := fun j => M.centerScale j (U j)
      let b := profileGain Q c₀ band
      let m := fun j : ℕ => if (2*(Q:ℝ))^D ≤ (2:ℝ)^j then ‖(U j).mass‖ else 0
      Summable m ∧ (∑' j, m j) ≤ 2 * (Q:ℝ)^(-c₀) ∧
      (∀ j, (W j).mass = 0) ∧
      ∀ i j : ℕ, (2*(Q:ℝ))^D ≤ (2:ℝ)^i → i ≤ j →
        ‖(W i).op ∘L (W j).op.adjoint‖ ≤
          E * min (b^2) ((Q:ℝ)^(M.homogeneousDimension+d) * ((2:ℝ)^i/(2:ℝ)^j)) := by
  obtain ⟨D,hD,E,hE,h⟩ := M.zeroMeanTT_finite hR hReg hScale hC hc₀ hle
  refine ⟨D,hD,E,hE,?_⟩
  intro Q hQ band U W b m
  have hm (j) : 0 ≤ m j := by unfold m; split <;> simp
  have hT (T : Finset ℕ) : (∑ j ∈ T, m j) ≤ 2 * (Q:ℝ)^(-c₀) := by
    unfold m
    rw [← sum_filter]
    exact (h Q hQ band _ (fun j hj => (mem_filter.mp hj).2)).1
  refine ⟨summable_of_sum_le hm hT, Real.tsum_le_of_sum_le hm hT,
    fun j => M.centerScale_mass j (U j), ?_⟩
  intro i j hi hij
  have hj := hi.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hij)
  have hs (k : ℕ) (hk : k ∈ ({i,j} : Finset ℕ)) : (2*(Q:ℝ))^D ≤ (2:ℝ)^k := by
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  exact (h Q hQ band _ hs).2.2 i (by simp) j (by simp) hij

end NilpotentActions.GradedModel
end

/-! Schur's estimate for the blocks of a finite column operator. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace

namespace NilpotentActions.GradedModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type*} (A : I → H →L[ℂ] H) (T : Finset I)

theorem block_norm_swap (i j : I) :
    ‖A i ∘L (A j).adjoint‖ = ‖A j ∘L (A i).adjoint‖ := by
  rw [← ContinuousLinearMap.adjoint.norm_map (A i ∘L (A j).adjoint),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem blockSchur_synthesis {R : ℝ}
    (hRow : ∀ i ∈ T, (∑ j ∈ T, ‖A i ∘L (A j).adjoint‖) ≤ R) (x : I → H) :
    ‖∑ i ∈ T, (A i).adjoint (x i)‖^2 ≤ R * ∑ i ∈ T, ‖x i‖^2 := by
  let y i := (A i).adjoint (x i)
  let B i j := ‖A i ∘L (A j).adjoint‖ * ‖x i‖^2
  have hOne (i j : I) : (⟪y i,y j⟫_ℂ).re ≤ (B i j + B j i)/2 := by
    have he := (A i ∘L (A j).adjoint).le_opNorm (x j)
    change ‖A i (y j)‖ ≤ _ at he
    have hxy : ⟪y i,y j⟫_ℂ = ⟪x i,A i (y j)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hxy]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_))
    unfold B
    rw [block_norm_swap A j i]
    nlinarith only [mul_nonneg (norm_nonneg (A i ∘L (A j).adjoint))
      (sq_nonneg (‖x i‖ - ‖x j‖))]
  have hDiag : (∑ i ∈ T, ∑ j ∈ T, B i j) ≤ R * ∑ i ∈ T, ‖x i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold B
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hRow i hi) (sq_nonneg _)
  calc
    _ = (⟪∑ i ∈ T, y i,∑ j ∈ T, y j⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = ∑ i ∈ T, ∑ j ∈ T, (⟪y i,y j⟫_ℂ).re := by
      rw [sum_inner]
      simp only [inner_sum,Complex.re_sum]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (B i j + B j i)/2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hOne i j
    _ = ∑ i ∈ T, ∑ j ∈ T, B i j := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f := fun i j => B j i)]
      ring
    _ ≤ _ := hDiag

/-- Row bounds for the block norms give a square function estimate on T. -/
theorem blockSchur {R : ℝ} (hR : 0 ≤ R)
    (hRow : ∀ i ∈ T, (∑ j ∈ T, ‖A i ∘L (A j).adjoint‖) ≤ R) (f : H) :
    (∑ i ∈ T, ‖A i f‖^2) ≤ R * ‖f‖^2 := by
  let x i := A i f
  let y := ∑ i ∈ T, (A i).adjoint (x i)
  let S := ∑ i ∈ T, ‖x i‖^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hE : S = (⟪y,f⟫_ℂ).re := by
    unfold y
    rw [sum_inner,Complex.re_sum]
    exact sum_congr rfl fun i _ => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (x i)).symm
  rcases hS.eq_or_lt with h | h
  · exact (show S ≤ R*‖f‖^2 by rw [← h]; positivity)
  apply le_of_mul_le_mul_left _ h
  calc
    S*S = S^2 := (sq _).symm
    _ ≤ (‖y‖*‖f‖)^2 := pow_le_pow_left₀ hS (hE.trans_le
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))) 2
    _ = ‖y‖^2 * ‖f‖^2 := mul_pow _ _ _
    _ ≤ (R*S)*‖f‖^2 := mul_le_mul_of_nonneg_right (blockSchur_synthesis A T hRow x) (sq_nonneg _)
    _ = S * (R*‖f‖^2) := by ring

end NilpotentActions.GradedModel
end

/-! Sum the near and far dyadic interactions separately. -/

noncomputable section
open Finset Real
open scoped Classical InnerProductSpace

namespace NilpotentActions.GradedModel

theorem one_le_profileLog {Q : ℕ} (hQ : 2 ≤ Q) : 1 ≤ log (2*(Q:ℝ)) := by
  have h : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have h' := Real.log_le_log (show (0:ℝ) < 2 by norm_num) h
  rw [log_mul (by norm_num) (by linarith)]
  linarith [Real.log_two_gt_d9]

/-- At distance L, the geometric estimate is already at most the square gain. -/
theorem profileLog_cutoff (p : ℕ) {c : ℝ} (hc : 0 < c) {Q : ℕ} (hQ : 2 ≤ Q)
    {b : ℝ} (hb : (Q:ℝ)^(-c) ≤ b) :
    ∃ L : ℕ, (Q:ℝ)^p / (2:ℝ)^L ≤ b^2 ∧
      (L:ℝ)+2 ≤ (2*((p:ℝ)+2*c)+3) * log (2*(Q:ℝ)) := by
  let q := (Q:ℝ)
  let a := (p:ℝ)+2*c
  let z := log (2*q)
  let L := ⌈2*a*z⌉₊
  have h2 : (2:ℝ) ≤ q := by unfold q; exact_mod_cast hQ
  have h1 : 1 ≤ q := by linarith
  have hq : 0 < q := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hz : 1 ≤ z := one_le_profileLog hQ
  have hz₀ : 0 ≤ z := by linarith
  have hL : 2*a*z ≤ L := Nat.le_ceil _
  have hl : a * log q ≤ (L:ℝ) * log 2 := by
    calc
      _ ≤ a*z := mul_le_mul_of_nonneg_left (log_le_log hq (show q ≤ 2*q by linarith)) ha
      _ = 2*a*z * (1/2) := by ring
      _ ≤ _ := mul_le_mul hL (by linarith [Real.log_two_gt_d9]) (by norm_num) (by positivity)
  have hp : q^a ≤ (2:ℝ)^L := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hq, Real.log_pow]
    exact hl
  have hpow : q^p * (q^c)^2 ≤ (2:ℝ)^L := by
    rw [← Real.rpow_natCast q p, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
    simpa only [Nat.cast_ofNat, mul_comm c (2:ℝ), a] using hp
  refine ⟨L,?_,?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
    rw [Real.rpow_neg hq.le, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact hpow
  · have hlt : (L:ℝ) < 2*a*z+1 := Nat.ceil_lt_add_one (by positivity)
    change (L:ℝ)+2 ≤ (2*a+3)*z
    linarith

theorem dyadic_min_sum {a b : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : a/(2:ℝ)^L ≤ b^2)
    (S : Finset ℕ) :
    (∑ k ∈ S, min (b^2) (a/(2:ℝ)^k)) ≤ ((L:ℝ)+2)*b^2 := by
  rw [← sum_filter_add_sum_filter_not S (fun k => k < L), add_mul]
  apply add_le_add
  · have hsub : S.filter (· < L) ⊆ range L :=
      fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    have hcard : (↑(S.filter (· < L)).card : ℝ) ≤ L := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_range L)
    refine (sum_le_sum fun k _ => min_le_left (b^2) (a/(2:ℝ)^k)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  · refine dyadic_mass_tail (by positivity) ha hL _ ?_ _ (fun k _ => min_le_right _ _)
    exact fun k hk => pow_le_pow_right₀ (by norm_num) (le_of_not_gt (mem_filter.mp hk).2)

private theorem dyadic_min_inj {a b E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    {L : ℕ} (hL : a/(2:ℝ)^L ≤ b^2)
    (S : Finset ℕ) (k : ℕ → ℕ) (hk : Set.InjOn k (S : Set ℕ)) (f : ℕ → ℝ)
    (hf : ∀ i ∈ S, f i ≤ E * min (b^2) (a/(2:ℝ)^(k i))) :
    (∑ i ∈ S, f i) ≤ E * (((L:ℝ)+2)*b^2) := by
  have h := dyadic_min_sum ha hL (S.image k)
  rw [sum_image hk] at h
  exact (sum_le_sum hf).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left h hE))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dyadicBlockSchur (A : ℕ → H →L[ℂ] H) (T : Finset ℕ) {p Q : ℕ}
    {E b c : ℝ} (hQ : 2 ≤ Q) (hc : 0 < c) (hb : (Q:ℝ)^(-c) ≤ b) (hE : 0 ≤ E)
    (hTT : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → ‖A i ∘L (A j).adjoint‖ ≤
      E * min (b^2) ((Q:ℝ)^p * ((2:ℝ)^i/(2:ℝ)^j))) (f : H) :
    (∑ i ∈ T, ‖A i f‖^2) ≤
      (2*E*(2*((p:ℝ)+2*c)+3)) * (b^2 * log (2*(Q:ℝ))) * ‖f‖^2 := by
  obtain ⟨L,hL,hLog⟩ := profileLog_cutoff p hc hQ hb
  have hlog := one_le_profileLog hQ
  have hlog₀ : 0 ≤ log (2*(Q:ℝ)) := by linarith
  have hOne (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hij : i ≤ j) :
      ‖A i ∘L (A j).adjoint‖ ≤ E * min (b^2) ((Q:ℝ)^p/(2:ℝ)^(j-i)) := by
    have he : (2:ℝ)^i / (2:ℝ)^j = 1 / (2:ℝ)^(j-i) := by
      rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add,
        Nat.add_sub_of_le hij, one_mul]
    simpa only [he, mul_one_div] using hTT i hi j hj hij
  refine blockSchur A T (by positivity) ?_ f
  intro i hi
  let F j := ‖A i ∘L (A j).adjoint‖
  have hUpper : (∑ j ∈ T.filter (i ≤ ·), F j) ≤ E*(((L:ℝ)+2)*b^2) := by
    refine dyadic_min_inj (by positivity) hE hL _ (fun j => j-i) ?_ F ?_
    · intro j hj k hk he
      have hu := (mem_filter.mp hj).2
      have hv := (mem_filter.mp hk).2
      dsimp only at hu hv he
      omega
    · intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact hOne i hi j hj hij
  have hLower : (∑ j ∈ T.filter (fun j => ¬ i ≤ j), F j) ≤ E*(((L:ℝ)+2)*b^2) := by
    refine dyadic_min_inj (by positivity) hE hL _ (fun j => i-j) ?_ F ?_
    · intro j hj k hk he
      have hu := (mem_filter.mp hj).2
      have hv := (mem_filter.mp hk).2
      dsimp only at hu hv he
      omega
    · intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact (block_norm_swap A i j).trans_le (hOne j hj i hi (le_of_not_ge hij))
  rw [← sum_filter_add_sum_filter_not T (i ≤ ·)]
  calc
    _ ≤ _ := add_le_add hUpper hLower
    _ = (2*E*b^2) * ((L:ℝ)+2) := by ring
    _ ≤ (2*E*b^2) * ((2*((p:ℝ)+2*c)+3) * log (2*(Q:ℝ))) :=
      mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = _ := by ring

end NilpotentActions.GradedModel
end

/-! Restore the mass to the square function. -/

noncomputable section
open Finset
open scoped Classical NNReal InnerProductSpace

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C c₀ : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

theorem comparisonKernel_contraction (j : ℕ) (f : M.LatticeL2) :
    ‖(M.comparisonKernel j).op f‖ ≤ ‖f‖ := by
  obtain ⟨_,_,h⟩ := M.comparisonKernel_bounds
  exact ((M.comparisonKernel j).op.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h j).op_norm)

theorem centerScale_square (j : ℕ) (U : ScaleKernel M) (f : M.LatticeL2) :
    ‖U.op f‖^2 ≤ 2 * (‖(M.centerScale j U).op f‖^2 + ‖U.mass‖^2 * ‖f‖^2) := by
  have he : U.op f = (M.centerScale j U).op f + U.mass • (M.comparisonKernel j).op f := by
    rw [centerScale_op,sub_apply,smul_apply, sub_add_cancel]
  have hu : ‖U.op f‖ ≤ ‖(M.centerScale j U).op f‖ + ‖U.mass‖ * ‖f‖ := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (M.comparisonKernel_contraction _ _) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  nlinarith only [sq_nonneg (‖(M.centerScale j U).op f‖ - ‖U.mass‖ * ‖f‖)]

private theorem sum_sq_le_of_sum_le {T : Finset ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hf : 0 ≤ f) (hs : (∑ j ∈ T, f j) ≤ B) :
    (∑ j ∈ T, (f j)^2) ≤ B^2 := by
  have hB : 0 ≤ B := (sum_nonneg (fun j _ => hf j)).trans hs
  calc
    _ ≤ ∑ j ∈ T, B * f j := sum_le_sum fun j hj => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((single_le_sum (f := f) (fun i _ => hf i) hj).trans hs) (hf j)
    _ ≤ _ := by rw [← mul_sum,sq]; exact mul_le_mul_of_nonneg_left hs hB

set_option maxHeartbeats 1000000 in
/-- Square function for the high profile minus either the walk or the low profile.
The dyadic cutoff does not depend on a variation exponent. -/
theorem profileSquare (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ H ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        let U := M.profileDifference hR hReg Q hQ band
        let b := profileGain Q c₀ band
        ∀ f : M.LatticeL2, (∑ j ∈ T, ‖(U j).op f‖^2) ≤
          H * (b^2 * Real.log (2*(Q:ℝ))) * ‖f‖^2 := by
  obtain ⟨D,hD,E,hE,h⟩ := M.zeroMeanTT_finite hR hReg hScale hC hc₀ hle
  let p := M.homogeneousDimension+d
  let J := 2*E*(2*((p:ℝ)+2*c₀)+3)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨D,hD,2*(J+4),by positivity,?_⟩
  intro Q hQ band T hT U b f
  let W j := M.centerScale j (U j)
  let z := Real.log (2*(Q:ℝ))
  have hz : 1 ≤ z := one_le_profileLog hQ
  have hb : (Q:ℝ)^(-c₀) ≤ b := (profileGain_bounds hQ hc₀ band).2.1
  obtain ⟨hm,_,hTT⟩ := h Q hQ band T hT
  have hW : (∑ i ∈ T, ‖(W i).op f‖^2) ≤ J * (b^2 * z) * ‖f‖^2 :=
    dyadicBlockSchur (p := p) (fun j => (W j).op) T hQ hc₀ hb hE₀ hTT f
  have hm' : (∑ j ∈ T, ‖(U j).mass‖^2) ≤ 4*(b^2 * z) := by
    refine (sum_sq_le_of_sum_le (f := fun j => ‖(U j).mass‖) (fun _ => norm_nonneg _)
      (hm.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))).trans ?_
    rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hz) (by norm_num)
  refine (sum_le_sum fun j (_ : j ∈ T) => M.centerScale_square j (U j) f).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add hW
    (mul_le_mul_of_nonneg_right hm' (sq_nonneg _))) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_
  unfold z
  ring

omit [M.ProductLaws] in
theorem latticeL2_hasSum_norm (f : M.LatticeL2) :
    HasSum (fun g => ‖f g‖^2) (‖f‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) f

omit [M.ProductLaws] in
/-- A square function bound implies a bound on the variation in every finite window. -/
theorem latticeSquare_variation {r : ℝ} (hr : 2 ≤ r) (T : Finset ℕ)
    (u : ℕ → M.LatticeL2) (S : Finset (M.Point ℤ)) :
    (∑ g ∈ S, finiteVariation r T (fun j => u j g)^2) ≤ 9 * ∑ j ∈ T, ‖u j‖^2 := by
  calc
    _ ≤ ∑ g ∈ S, 9 * ∑ j ∈ T, ‖u j g‖^2 := by
      refine sum_le_sum fun g _ => ?_
      refine (pow_le_pow_left₀ (finiteVariation_nonneg _ _ _)
        (finiteVariation_le_three_mul_sqrt hr T (fun j => u j g)) 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
      norm_num
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
      have h := M.latticeL2_hasSum_norm (u j)
      exact (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem comparisonKernel_variation {r : ℝ} (hr : 2 < r) (T : Finset ℕ)
    (f : M.LatticeL2) (S : Finset (M.Point ℤ)) :
    (∑ g ∈ S, finiteVariation r T (fun j => (M.comparisonKernel j).op f g)^2) ≤
      martingaleVariationConstant r * ‖f‖^2 := by
  have h := M.latticeL2_hasSum_norm f
  obtain ⟨hs,hv⟩ := M.dyadicWalkVariation hr T f h.summable
  rw [h.tsum_eq] at hv
  simp only [comparisonKernel_apply]
  exact (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hv

end NilpotentActions.GradedModel
end

/-! The scalar variation estimates. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C c₀ : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

/-- The high profile for band = false and the high minus low profile for band = true. -/
def profileBand (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool) (j : ℕ) : ScaleKernel M :=
  let high := M.profileScale hR hReg (2*Q) (by omega) j
  if band then high.diff (M.profileScale hR hReg Q (by omega) j) else high

theorem profileBand_op (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool) (j : ℕ) :
    (M.profileBand hR hReg Q hQ band j).op =
      (M.profileScale hR hReg (2*Q) (by omega) j).op -
      (if band then (M.profileScale hR hReg Q (by omega) j).op else 0) := by
  cases band <;> simp [profileBand,ScaleKernel.op_diff]

private theorem profileBand_window {r : ℝ} (hr : 2 < r) (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
    (T : Finset ℕ) (f : M.LatticeL2) (S : Finset (M.Point ℤ)) :
    let U := M.profileDifference hR hReg Q hQ band
    let P := M.profileBand hR hReg Q hQ band
    let b := profileGain Q c₀ band
    (∑ g ∈ S, finiteVariation r T (fun j => (P j).op f g)^2) ≤
      2 * (9 * (∑ j ∈ T, ‖(U j).op f‖^2) +
        martingaleVariationConstant r * (b^2 * Real.log (2*(Q:ℝ))) * ‖f‖^2) := by
  intro U P b
  let V g := finiteVariation r T (fun j => (U j).op f g)
  let J g := finiteVariation r T (fun j => (M.comparisonKernel j).op f g)
  let Z g := if band then 0 else J g
  have hV : (∑ g ∈ S, (V g)^2) ≤ 9 * ∑ j ∈ T, ‖(U j).op f‖^2 :=
    M.latticeSquare_variation hr.le T (fun j => (U j).op f) S
  have hLog := one_le_profileLog hQ
  have hLog₀ := zero_le_one.trans hLog
  have hK := martingaleVariationConstant_pos hr
  have hZ : (∑ g ∈ S, (Z g)^2) ≤
      martingaleVariationConstant r * (b^2 * Real.log (2*(Q:ℝ))) * ‖f‖^2 := by
    unfold Z b profileGain
    cases band
    · simp only [Bool.false_eq_true, ↓reduceIte, one_pow, one_mul]
      refine (M.comparisonKernel_variation hr T f S).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hLog) (sq_nonneg _)
    · simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      positivity
  have hOne (g) : finiteVariation r T (fun j => (P j).op f g) ≤ V g + Z g := by
    unfold Z V U P
    cases band
    · let u j := (M.profileDifference hR hReg Q hQ false j).op f g
      let v j := (M.comparisonKernel j).op f g
      have he : (fun j => (M.profileBand hR hReg Q hQ false j).op f g) = u+v := by
        funext j
        simp [u,v,profileDifference,profileBand,ScaleKernel.op_diff]
      rw [he]
      exact finiteVariation_add_le (by linarith) T u v
    · rw [ite_eq_left rfl, add_zero]
      exact le_rfl
  calc
    _ ≤ ∑ g ∈ S, 2 * ((V g)^2 + (Z g)^2) := by
      refine sum_le_sum fun g _ => ?_
      refine (pow_le_pow_left₀ (finiteVariation_nonneg _ _ _) (hOne g) 2).trans ?_
      nlinarith only [sq_nonneg (V g-Z g)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hV hZ) (by norm_num)

theorem profileVariation_sq (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ r : ℝ, 2 < r → ∃ H ≥ (0:ℝ),
    ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        ∀ f : M.LatticeL2,
        let P := M.profileBand hR hReg Q hQ band
        let b := profileGain Q c₀ band
        let V := fun g => finiteVariation r T (fun j => (P j).op f g)
        Summable (fun g => (V g)^2) ∧
          (∑' g, (V g)^2) ≤ H * (b^2 * Real.log (2*(Q:ℝ))) * ‖f‖^2 := by
  obtain ⟨D,hD,L,hL,h⟩ := M.profileSquare hR hReg hScale hC hc₀ hle
  refine ⟨D,hD,?_⟩
  intro r hr
  let J := martingaleVariationConstant r
  have hJ : 0 < J := martingaleVariationConstant_pos hr
  let H := 2*(9*L+J)
  refine ⟨H,by unfold H; positivity,?_⟩
  intro Q hQ band T hT f P b V
  have hT' (S : Finset (M.Point ℤ)) : (∑ g ∈ S, (V g)^2) ≤
      H * (b^2 * Real.log (2*(Q:ℝ))) * ‖f‖^2 := by
    refine (M.profileBand_window (c₀ := c₀) hR hReg hr Q hQ band T f S).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h Q hQ band T hT f)
        (show (0:ℝ) ≤ 9 by norm_num)) le_rfl) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_
    unfold H J b
    ring
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hT',
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hT'⟩

theorem sqrt_profile_estimate {X H b z y : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (h : X ≤ H * (b^2*z) * y^2) :
    Real.sqrt X ≤ Real.sqrt H * b * Real.sqrt z * y := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hH,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hb,Real.sqrt_sq hy,mul_assoc (Real.sqrt H) b]

/-- The cutoff is uniform in r. The two choices of band have respective gains
1 and Q raised to the power -c₀. -/
theorem profileVariation (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ r : ℝ, 2 < r → ∃ H ≥ (0:ℝ),
    ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        ∀ f : M.LatticeL2,
        let P := M.profileBand hR hReg Q hQ band
        let b := profileGain Q c₀ band
        let V := fun g => finiteVariation r T (fun j => (P j).op f g)
        Summable (fun g => (V g)^2) ∧
          Real.sqrt (∑' g, (V g)^2) ≤ H * b * Real.sqrt (Real.log (2*(Q:ℝ))) * ‖f‖ := by
  obtain ⟨D,hD,h⟩ := M.profileVariation_sq hR hReg hScale hC hc₀ hle
  refine ⟨D,hD,?_⟩
  intro r hr
  obtain ⟨H,hH,hv⟩ := h r hr
  refine ⟨Real.sqrt H,Real.sqrt_nonneg _,?_⟩
  intro Q hQ band T hT f P b V
  obtain ⟨hs,hb⟩ := hv Q hQ band T hT f
  obtain ⟨hp,hb',_⟩ := profileGain_bounds hQ hc₀ band
  exact ⟨hs,sqrt_profile_estimate hH (hp.le.trans hb') (zero_le_one.trans (one_le_profileLog hQ))
    (norm_nonneg _) hb⟩

end NilpotentActions.GradedModel
end

/-! Compare the variation of a Euclidean path with the variations of
its coordinates. -/

noncomputable section
open Finset
open scoped Classical

namespace NilpotentActions.GradedModel

variable {I E : Type*} {r : ℝ}

private theorem minkowski_coords {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (T : Finset J) (S : Finset I) (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ j ∈ T, (∑ i ∈ S, f i j)^p)^(1/p) ≤
      ∑ i ∈ S, (∑ j ∈ T, (f i j)^p)^(1/p) := by
  have hp₀ := zero_lt_one.trans_le hp
  induction S using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp₀.ne',Real.zero_rpow (show p⁻¹ ≠ 0 by positivity)]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    refine (Real.Lp_add_le_of_nonneg T hp
      (f := f i) (g := fun j => ∑ k ∈ S, f k j) (fun j _ => hf i j)
      (fun j _ => sum_nonneg fun k _ => hf k j)).trans ?_
    exact add_le_add le_rfl ih

private theorem variationIncrements_sq [NormedAddCommGroup E] (hr : 2 ≤ r)
    (U : Finset ℕ) (a : ℕ → E) :
    (variationIncrements r U a)^2 =
      (∑ e ∈ variationEdges U, (‖a e.2 - a e.1‖^2)^(r/2))^(1/(r/2)) := by
  have h₀ : 0 < r := by linarith
  have he (x : E) : (‖x‖^2)^(r/2) = ‖x‖^r := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, show 2*(r/2) = r by ring]
  unfold variationIncrements
  simp only [he]
  rw [← Real.rpow_mul_natCast (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    Nat.cast_ofNat, show 1/r*2 = 1/(r/2) by field_simp]

variable [Fintype I]

/-- Minkowski in exponent r/2 on the edge set of a fixed subsequence. -/
theorem euclideanIncrements_sq (hr : 2 ≤ r) (U : Finset ℕ)
    (a : ℕ → EuclideanSpace ℂ I) :
    (variationIncrements r U a)^2 ≤ ∑ i, (variationIncrements r U (fun j => a j i))^2 := by
  simp only [variationIncrements_sq hr, EuclideanSpace.norm_sq_eq]
  exact minkowski_coords (show 1 ≤ r/2 by linarith) (variationEdges U) univ
    (fun i e => ‖a e.2 i - a e.1 i‖^2) (fun _ _ => sq_nonneg _)

/-- The constant is uniform in the number of coordinates. -/
theorem euclideanVariation_sq (hr : 2 ≤ r) (T : Finset ℕ)
    (a : ℕ → EuclideanSpace ℂ I) :
    (finiteVariation r T a)^2 ≤ 4 * ∑ i, (finiteVariation r T (fun j => a j i))^2 := by
  let S := ∑ i, (finiteVariation r T (fun j => a j i))^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hM : variationPeak T a ≤ Real.sqrt S := by
    refine variationPeak_le (Real.sqrt_nonneg _) fun j hj => Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_finiteVariation hj r (fun j => a j i)) 2
  have hV : variationOsc r T a ≤ Real.sqrt S := by
    refine variationOsc_le fun U hU => Real.le_sqrt_of_sq_le ?_
    refine (euclideanIncrements_sq hr U a).trans ?_
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (variationIncrements_nonneg _ _ _)
      (variationIncrements_le hU r (fun j => a j i)) 2
  refine (pow_le_pow_left₀ (finiteVariation_nonneg r T a) (add_le_add hM hV) 2).trans_eq ?_
  rw [← two_mul,mul_pow, Real.sq_sqrt hS, show (2:ℝ)^2 = 4 by norm_num]

end NilpotentActions.GradedModel
end

/-! Uniform variation estimates for finite coefficient vectors. -/

noncomputable section
open Finset
open scoped Classical NNReal ENNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

/-- Turn a coefficient array with summable energy into a family of lattice inputs. -/
theorem packLatticeCoefficients {I : Type*} [Fintype I] (a : M.Point ℤ → I → ℂ)
    (h : Summable (fun g => ∑ i, ‖a g i‖^2)) :
    ∃ f : I → M.LatticeL2, (∀ i g, f i g = a g i) ∧
      (∑ i, ‖f i‖^2) = ∑' g, ∑ i, ‖a g i‖^2 := by
  have hs (i : I) : Summable (fun g => ‖a g i‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun g => single_le_sum (f := fun k => ‖a g k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h
  have hm (i : I) : Memℓp (fun g => a g i) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs i
  let f (i : I) : M.LatticeL2 := ⟨fun g => a g i,hm i⟩
  refine ⟨f,fun _ _ => rfl,?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => hs i)]
  exact sum_congr rfl fun i _ => (M.latticeL2_hasSum_norm (f i)).tsum_eq.symm

variable [M.ProductLaws] {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ}
  {B R c C c₀ : ℝ} {K N : ℝ≥0} (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

/-- Apply one scalar kernel to each coordinate, at a fixed lattice point g. -/
def kernelVector {I : Type*} [Fintype I] (k : ScaleKernel M) (f : I → M.LatticeL2)
    (g : M.Point ℤ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i => k.op (f i) g

theorem kernelVector_apply {I : Type*} [Fintype I] (k : ScaleKernel M) (f : I → M.LatticeL2)
    (g : M.Point ℤ) (i : I) : M.kernelVector k f g i = k.op (f i) g := rfl

theorem vectorProfileVariation_sq (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ r : ℝ, 2 < r → ∃ H ≥ (0:ℝ),
    ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        ∀ {I : Type*} [Fintype I] (f : I → M.LatticeL2),
        let P := M.profileBand hR hReg Q hQ band
        let b := profileGain Q c₀ band
        let V := fun g => finiteVariation r T (fun j => M.kernelVector (P j) f g)
        Summable (fun g => (V g)^2) ∧
          (∑' g, (V g)^2) ≤ H * (b^2 * Real.log (2*(Q:ℝ))) * ∑ i, ‖f i‖^2 := by
  obtain ⟨D,hD,h⟩ := M.profileVariation_sq hR hReg hScale hC hc₀ hle
  refine ⟨D,hD,?_⟩
  intro r hr
  obtain ⟨L,hL,hv⟩ := h r hr
  refine ⟨4*L,by positivity,?_⟩
  intro Q hQ band T hT I inst f P b V
  let W (i : I) (g : M.Point ℤ) := finiteVariation r T (fun j => (P j).op (f i) g)
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, (V g)^2) ≤
      4*L * (b^2 * Real.log (2*(Q:ℝ))) * ∑ i, ‖f i‖^2 := by
    calc
      _ ≤ ∑ g ∈ S, 4 * ∑ i, (W i g)^2 :=
        sum_le_sum fun g _ => euclideanVariation_sq hr.le T (fun j => M.kernelVector (P j) f g)
      _ = 4 * ∑ i, ∑ g ∈ S, (W i g)^2 := by rw [← mul_sum,sum_comm]
      _ ≤ 4 * ∑ i, L * (b^2 * Real.log (2*(Q:ℝ))) * ‖f i‖^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
        obtain ⟨hs,hb⟩ := hv Q hQ band T hT (f i)
        exact (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hb
      _ = _ := by rw [← mul_sum]; ring
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

/-- Both the cutoff and the variation constant are chosen before the coefficient space. -/
theorem vectorProfileVariation (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hle : c₀ ≤ c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ r : ℝ, 2 < r → ∃ H ≥ (0:ℝ),
    ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
        ∀ {I : Type*} [Fintype I] (f : I → M.LatticeL2),
        let P := M.profileBand hR hReg Q hQ band
        let b := profileGain Q c₀ band
        let V := fun g => finiteVariation r T (fun j => M.kernelVector (P j) f g)
        Summable (fun g => (V g)^2) ∧
          Real.sqrt (∑' g, (V g)^2) ≤
            H * b * Real.sqrt (Real.log (2*(Q:ℝ))) * Real.sqrt (∑ i, ‖f i‖^2) := by
  obtain ⟨D,hD,h⟩ := M.vectorProfileVariation_sq hR hReg hScale hC hc₀ hle
  refine ⟨D,hD,?_⟩
  intro r hr
  obtain ⟨H,hH,hv⟩ := h r hr
  refine ⟨Real.sqrt H,Real.sqrt_nonneg _,?_⟩
  intro Q hQ band T hT I inst f P b V
  obtain ⟨hs,hb⟩ := hv Q hQ band T hT f
  obtain ⟨hp,hb',_⟩ := profileGain_bounds hQ hc₀ band
  refine ⟨hs,sqrt_profile_estimate hH (hp.le.trans hb') (zero_le_one.trans (one_le_profileLog hQ))
    (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact hb

end NilpotentActions.GradedModel
end
