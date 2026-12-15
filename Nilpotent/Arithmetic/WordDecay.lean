module

public import Nilpotent.Arithmetic.PolynomialDifferences

/-!
# Word decay
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions

def rectangleSum : {m : ℕ} → (Fin m → ℕ) → ((Fin m → ℕ) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | m+1, u, f => ∑ j ∈ range (u 0), rectangleSum (fun i => u i.succ) (fun r => f (Fin.cons j r))

theorem rectangleSum_finsetSum {ι : Type*} (s : Finset ι) {m : ℕ}
    (u : Fin m → ℕ) (f : ι → (Fin m → ℕ) → ℂ) :
    rectangleSum u (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, rectangleSum u (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rectangleSum,ih]
    exact sum_comm

theorem rectangleSum_sub {m : ℕ} (u : Fin m → ℕ) (f g : (Fin m → ℕ) → ℂ) :
    rectangleSum u (fun r => f r-g r) = rectangleSum u f-rectangleSum u g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rectangleSum,ih,sum_sub_distrib]

def abelSlice {m : ℕ} (W : (Fin (m+1) → ℕ) → ℂ) (j : ℕ) (r : Fin m → ℕ) : ℂ :=
  W (Fin.cons j r)

def abelSliceDiff {m : ℕ} (W : (Fin (m+1) → ℕ) → ℂ) (j : ℕ) (r : Fin m → ℕ) : ℂ :=
  abelSlice W (j+1) r-abelSlice W j r

def abelPrefix {m : ℕ} (a : (Fin (m+1) → ℕ) → ℂ) (j : ℕ) (r : Fin m → ℕ) : ℂ :=
  ∑ k ∈ range j, a (Fin.cons k r)

theorem rectangleSum_abelPrefix {m : ℕ} (u : Fin m → ℕ) (a : (Fin (m+1) → ℕ) → ℂ) (j : ℕ) :
    rectangleSum u (abelPrefix a j) = rectangleSum (Fin.cons j u) a := by
  change rectangleSum u (fun r => ∑ k ∈ range j, a (Fin.cons k r)) = _
  rw [rectangleSum_finsetSum]
  simp only [rectangleSum,Fin.cons_zero,Fin.cons_succ]

def AbelWeightBound (T : ℕ) (s : ℝ) : {m : ℕ} → ((Fin m → ℕ) → ℂ) → ℝ → Prop
  | 0, W, C => ‖W Fin.elim0‖ ≤ C
  | _+1, W, C =>
    AbelWeightBound T s (abelSlice W (T-1)) C ∧
      ∀ j < T-1, AbelWeightBound T s (abelSliceDiff W j) (C*s)

theorem rectangleSum_by_parts {m : ℕ} (a W : (Fin (m+1) → ℕ) → ℂ) (T : ℕ) :
    rectangleSum (fun _ => T) (fun r => W r*a r) =
      rectangleSum (fun _ => T) (fun r => abelSlice W (T-1) r*abelPrefix a T r) -
      ∑ j ∈ range (T-1), rectangleSum (fun _ => T) (fun r => abelSliceDiff W j r*abelPrefix a (j+1) r) := by
  have he (r : Fin m → ℕ) : (∑ j ∈ range T, W (Fin.cons j r)*a (Fin.cons j r)) =
      abelSlice W (T-1) r*abelPrefix a T r -
        ∑ j ∈ range (T-1), abelSliceDiff W j r*abelPrefix a (j+1) r := by
    simpa only [abelSlice,abelSliceDiff,abelPrefix,smul_eq_mul] using
      sum_range_by_parts (fun j => W (Fin.cons j r)) (fun j => a (Fin.cons j r)) T
  simp only [rectangleSum]
  rw [← rectangleSum_finsetSum]
  simp_rw [he]
  rw [rectangleSum_sub,rectangleSum_finsetSum]

theorem boxAbel_discrete {m T : ℕ} {s C B : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {a W : (Fin m → ℕ) → ℂ} (hW : AbelWeightBound T s W C)
    (ha : ∀ u : Fin m → ℕ, (∀ i, u i ≤ T) → ‖rectangleSum u a‖ ≤ B) :
    ‖rectangleSum (fun _ => T) (fun r => W r*a r)‖ ≤ C*(1+((T-1 : ℕ) : ℝ)*s)^m*B := by
  let q := 1+((T-1 : ℕ) : ℝ)*s
  change ‖rectangleSum (fun _ => T) (fun r => W r*a r)‖ ≤ C*q^m*B
  induction m generalizing C with
  | zero =>
    have hW₀ : ‖W Fin.elim0‖ ≤ C := hW
    have ha₀ : ‖a Fin.elim0‖ ≤ B := ha Fin.elim0 fun i => Fin.elim0 i
    simpa [rectangleSum,norm_mul] using mul_le_mul hW₀ ha₀ (norm_nonneg _) hC
  | succ m ih =>
    obtain ⟨hEnd,hDiff⟩ := hW
    have hprefix (j : ℕ) (hj : j ≤ T) (u : Fin m → ℕ) (hu : ∀ i, u i ≤ T) :
        ‖rectangleSum u (abelPrefix a j)‖ ≤ B := by
      rw [rectangleSum_abelPrefix]
      exact ha _ (Fin.cases (by simpa using hj) fun i => by simpa using hu i)
    have he := ih hC hEnd (hprefix T le_rfl)
    have hd (j : ℕ) (hj : j ∈ range (T-1)) :
        ‖rectangleSum (fun _ => T) (fun r => abelSliceDiff W j r*abelPrefix a (j+1) r)‖ ≤
          (C*s)*q^m*B := by
      have hj' := mem_range.mp hj
      exact ih (mul_nonneg hC hs) (hDiff j hj') (hprefix (j+1) (by omega))
    have hsum : ‖∑ j ∈ range (T-1), rectangleSum (fun _ => T)
        (fun r => abelSliceDiff W j r*abelPrefix a (j+1) r)‖ ≤
        ((T-1 : ℕ) : ℝ)*((C*s)*q^m*B) := by
      apply (norm_sum_le _ _).trans
      simpa using sum_le_sum (g := fun _ => (C*s)*q^m*B) hd
    rw [rectangleSum_by_parts]
    refine ((norm_sub_le _ _).trans (add_le_add he hsum)).trans_eq ?_
    simp only [pow_succ]
    dsimp [q]
    ring

theorem boxAbel {m T : ℕ} {t C B : ℝ} (ht : 0 < t) (hT : (T : ℝ) ≤ t) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {a W : (Fin m → ℕ) → ℂ} (hW : AbelWeightBound T t⁻¹ W C)
    (ha : ∀ u : Fin m → ℕ, (∀ i, u i ≤ T) → ‖rectangleSum u a‖ ≤ B) :
    ‖rectangleSum (fun _ => T) (fun r => W r*a r)‖ ≤ (2 : ℝ)^m*C*B := by
  have hs : 0 ≤ t⁻¹ := (inv_pos.mpr ht).le
  have hscale : ((T-1 : ℕ) : ℝ)*t⁻¹ ≤ 1 := by
    calc
      _ ≤ t*t⁻¹ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hT) hs
      _ = _ := mul_inv_cancel₀ ht.ne'
  refine (boxAbel_discrete hs hC hB hW ha).trans ?_
  rw [mul_comm ((2 : ℝ)^m) C]
  gcongr
  linarith

structure AbelDerivatives {m : ℕ} (G : Finset (Fin m) → (Fin m → ℝ) → ℂ) (C : ℝ) : Prop where
  bounded : ∀ J x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ‖G J x‖ ≤ C
  derivative : ∀ J i, i ∉ J → ∀ x,
    HasDerivAt (fun s => G J (Function.update x i s)) (G (insert i J) x) (x i)

private theorem cons_mem_unit_box {m : ℕ} {v : ℝ} {x : Fin m → ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, Fin.cons (α := fun _ => ℝ) v x i ∈ Set.Icc (0 : ℝ) 1 :=
  Fin.cases (by simpa using hv) fun i => by simpa using hx i

private theorem AbelDerivatives.slice {m : ℕ} {C : ℝ}
    {G : Finset (Fin (m+1)) → (Fin (m+1) → ℝ) → ℂ}
    (h : AbelDerivatives G C) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    AbelDerivatives (fun J x => G (J.map (Fin.succEmb m)) (Fin.cons v x)) C := by
  refine ⟨fun J x hx => h.bounded _ _ (cons_mem_unit_box hv hx),?_⟩
  intro J i hi x
  have hi' : i.succ ∉ J.map (Fin.succEmb m) := by simpa using hi
  simp only [Fin.cons_update,Finset.map_insert]
  exact h.derivative (J.map (Fin.succEmb m)) i.succ hi' (Fin.cons v x)

private theorem AbelDerivatives.sliceDiff {m : ℕ} {C u v : ℝ}
    {G : Finset (Fin (m+1)) → (Fin (m+1) → ℝ) → ℂ}
    (h : AbelDerivatives G C) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    AbelDerivatives (fun J x => G (J.map (Fin.succEmb m)) (Fin.cons v x)-
      G (J.map (Fin.succEmb m)) (Fin.cons u x)) (C*(v-u)) := by
  constructor
  · intro J x hx
    have hzero : (0 : Fin (m+1)) ∉ J.map (Fin.succEmb m) := by simp
    have hder (w : ℝ) :
        HasDerivAt (fun s => G (J.map (Fin.succEmb m)) (Fin.cons s x))
          (G (insert 0 (J.map (Fin.succEmb m))) (Fin.cons w x)) w := by
      have he (s : ℝ) : Function.update (Fin.cons (α := fun _ => ℝ) w x) 0 s = Fin.cons s x := by
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp
      simpa only [he,Fin.cons_zero] using h.derivative (J.map (Fin.succEmb m)) 0 hzero (Fin.cons w x)
    refine norm_image_sub_le_of_norm_deriv_le_segment' (fun w _ => (hder w).hasDerivWithinAt)
      (fun w hw => h.bounded _ _ (cons_mem_unit_box ⟨hu.trans hw.1,hw.2.le.trans hv⟩ hx))
      v ⟨huv,le_rfl⟩
  · intro J i hi x
    have hV := (h.slice v ⟨hu.trans huv,hv⟩).derivative J i hi x
    have hU := (h.slice u ⟨hu,huv.trans hv⟩).derivative J i hi x
    exact hV.sub hU

theorem AbelDerivatives.sample {m T : ℕ} {t C : ℝ} (ht : 0 < t) (hT : (T : ℝ) ≤ t)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℂ} (h : AbelDerivatives G C) :
    AbelWeightBound T t⁻¹ (fun r => G ∅ (fun i => (r i : ℝ)/t)) C := by
  have hGrid (j : ℕ) (hj : j ≤ T) : (j : ℝ)/t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one₀ ht).mpr ((Nat.cast_le.mpr hj).trans hT)⟩
  induction m generalizing C with
  | zero =>
    exact h.bounded _ _ fun i => Fin.elim0 i
  | succ m ih =>
    have hcons (v : ℕ) (r : Fin m → ℕ) :
        (fun i => (Fin.cons (α := fun _ => ℕ) v r i : ℝ)/t) =
          Fin.cons (α := fun _ => ℝ) ((v : ℝ)/t) (fun i => (r i : ℝ)/t) := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    constructor
    · change AbelWeightBound T t⁻¹ (fun r => G ∅
        (fun i => (Fin.cons (α := fun _ => ℕ) (T-1) r i : ℝ)/t)) C
      have he := ih (h.slice ((T-1 : ℕ) / t) (hGrid (T-1) (Nat.sub_le _ _)))
      simpa only [hcons,map_empty] using he
    · intro j hj
      have hj₀ := hGrid j (by omega)
      have hj₁ := hGrid (j+1) (by omega)
      have huv : (j : ℝ)/t ≤ ((j+1 : ℕ) : ℝ)/t := by gcongr; omega
      have he := ih (h.sliceDiff hj₀.1 hj₁.2 huv)
      have hstep : ((j+1 : ℕ) : ℝ)/t-(j : ℝ)/t = t⁻¹ := by
        push_cast
        rw [← sub_div,add_sub_cancel_left,one_div]
      rw [hstep] at he
      change AbelWeightBound T t⁻¹ (fun r =>
        G ∅ (fun i => (Fin.cons (α := fun _ => ℕ) (j+1) r i : ℝ)/t)-
          G ∅ (fun i => (Fin.cons (α := fun _ => ℕ) j r i : ℝ)/t)) (C*t⁻¹)
      simpa only [hcons,map_empty] using he

theorem boxAbel_of_derivatives {m T : ℕ} {t C B : ℝ} (ht : 0 < t) (hT : (T : ℝ) ≤ t)
    (hC : 0 ≤ C) (hB : 0 ≤ B) {a : (Fin m → ℕ) → ℂ} {G : Finset (Fin m) → (Fin m → ℝ) → ℂ}
    (h : AbelDerivatives G C)
    (ha : ∀ u : Fin m → ℕ, (∀ i, u i ≤ T) → ‖rectangleSum u a‖ ≤ B) :
    ‖rectangleSum (fun _ => T) (fun r => G ∅ (fun i => (r i : ℝ)/t)*a r)‖ ≤ (2 : ℝ)^m*C*B :=
  boxAbel ht hT hC hB (h.sample ht hT) ha

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem sum_translate_supported {X R : Type*} [AddCommGroup X] [AddCommMonoid R] [DecidableEq X]
    (S B : Finset X) (f : X → R) (hzero : ∀ x ∉ S, f x = 0) (t : X)
    (hcover : ∀ x ∈ S, x-t ∈ B) :
    (∑ x ∈ B, f (x+t)) = ∑ x ∈ S, f x := by
  let A := S.image (·-t)
  have hA : A ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hcover y hy
  rw [← sum_subset hA]
  · change (∑ x ∈ S.image (·-t), f (x+t)) = _
    rw [sum_image]
    · exact sum_congr rfl fun x _ => by rw [sub_add_cancel]
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
  · intro x _ hx
    apply hzero
    intro hx'
    exact hx (mem_image.mpr ⟨x+t,hx',add_sub_cancel_right _ _⟩)

theorem largeRectangle_from_Abel {m T : ℕ} {t H L R δ : ℝ}
    (ht : 0 < t) (hT : (T : ℝ) ≤ t) (hH : 0 < H) (hL : 0 < L) (hR : 0 < R) (hδ : 0 < δ)
    {Z A : Type*} (zs : Finset Z) (as : Finset A) (c : Z → A → ℂ)
    (hc : ∀ z ∈ zs, (∑ a ∈ as, ‖c z a‖) ≤ L)
    (W : Z → (Fin m → ℕ) → ℂ) (hW : ∀ z ∈ zs, AbelWeightBound T t⁻¹ (W z) H)
    (F : Z → A → (Fin m → ℕ) → ℂ) (hsize : (zs.card : ℝ) ≤ R)
    (hlarge : δ ≤ ‖∑ z ∈ zs, ∑ a ∈ as, c z a *
      rectangleSum (fun _ => T) (fun r => W z r*F z a r)‖) :
    ∃ z ∈ zs, ∃ a ∈ as, ∃ u : Fin m → ℕ, (∀ i, u i ≤ T) ∧
      δ/(2*R*L*(2 : ℝ)^m*H) ≤ ‖rectangleSum u (F z a)‖ := by
  let b := δ/(2*R*L*(2 : ℝ)^m*H)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  by_contra! hnone
  have hrect (z : Z) (hz : z ∈ zs) (a : A) (ha : a ∈ as) :
      ‖rectangleSum (fun _ => T) (fun r => W z r*F z a r)‖ ≤ (2 : ℝ)^m*H*b :=
    boxAbel ht hT hH.le hb (hW z hz) (fun u hu => (hnone z hz a ha u hu).le)
  have hrow (z : Z) (hz : z ∈ zs) :
      ‖∑ a ∈ as, c z a*rectangleSum (fun _ => T) (fun r => W z r*F z a r)‖ ≤
        L*((2 : ℝ)^m*H*b) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ as, ‖c z a‖*((2 : ℝ)^m*H*b) := sum_le_sum fun a ha => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hrect z hz a ha) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hc z hz) (by positivity)
  have hbnd : δ ≤ R*(L*((2 : ℝ)^m*H*b)) := by
    refine (hlarge.trans (norm_sum_le _ _)).trans ?_
    calc
      _ ≤ ∑ z ∈ zs, L*((2 : ℝ)^m*H*b) := sum_le_sum hrow
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsize (by positivity)
  have he : R*(L*((2 : ℝ)^m*H*b)) = δ/2 := by
    dsimp [b]
    field_simp
    <;> ring
  rw [he] at hbnd
  linarith

theorem rectangleSum_congr_of_lt {m : ℕ} (u : Fin m → ℕ) {f g : (Fin m → ℕ) → ℂ}
    (h : ∀ r : Fin m → ℕ, (∀ i, r i < u i) → f r = g r) :
    rectangleSum u f = rectangleSum u g := by
  induction m with
  | zero =>
    exact h Fin.elim0 fun i => Fin.elim0 i
  | succ m ih =>
    simp only [rectangleSum]
    apply sum_congr rfl
    intro j hj
    apply ih
    intro r hr
    exact h (Fin.cons j r)
      (Fin.cases (by simpa using mem_range.mp hj) fun i => by simpa using hr i)

theorem rectangleSum_full_const (m T : ℕ) (c : ℂ) :
    rectangleSum (m := m) (fun _ => T) (fun _ => c) = (T : ℂ)^m*c := by
  induction m with
  | zero => simp [rectangleSum]
  | succ m ih =>
    simp only [rectangleSum,ih,sum_const,card_range,nsmul_eq_mul,pow_succ',mul_assoc]

theorem rectangleSum_mul_left {m : ℕ} (u : Fin m → ℕ) (c : ℂ) (f : (Fin m → ℕ) → ℂ) :
    rectangleSum u (fun x => c*f x) = c*rectangleSum u f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rectangleSum,ih,mul_sum]

theorem largeRectangle_of_translated_expansion {m T : ℕ} (hT₀ : 0 < T) {t H L R δ scale : ℝ}
    (ht : 0 < t) (hT : (T : ℝ) ≤ t) (hH : 0 < H) (hL : 0 < L) (hR : 0 < R)
    (hδ : 0 < δ) (hscale : 0 < scale)
    {X A : Type*} [AddCommGroup X] [DecidableEq X]
    (support zs : Finset X) (as : Finset A) (f : X → ℂ) (hf : ∀ x ∉ support, f x = 0)
    (shift : (Fin m → ℕ) → X)
    (hcover : ∀ r : Fin m → ℕ, (∀ i, r i < T) → ∀ x ∈ support, x-shift r ∈ zs)
    (c : X → A → ℂ) (hc : ∀ z ∈ zs, (∑ a ∈ as, ‖c z a‖) ≤ L)
    (W : X → (Fin m → ℕ) → ℂ) (hW : ∀ z ∈ zs, AbelWeightBound T t⁻¹ (W z) H)
    (F : X → A → (Fin m → ℕ) → ℂ) (hsize : (zs.card : ℝ) ≤ R)
    (hExpand : ∀ z ∈ zs, ∀ r : Fin m → ℕ, (∀ i, r i < T) →
      f (z+shift r) = ∑ a ∈ as, c z a*(W z r*F z a r))
    (hlarge : δ ≤ ‖(scale : ℂ)⁻¹*(∑ x ∈ support, f x)‖) :
    ∃ z ∈ zs, ∃ a ∈ as, ∃ u : Fin m → ℕ, (∀ i, u i ≤ T) ∧
      ((T : ℝ)^m*scale*δ)/(2*R*L*(2 : ℝ)^m*H) ≤ ‖rectangleSum u (F z a)‖ := by
  have hA :
      (∑ z ∈ zs, ∑ a ∈ as, c z a*rectangleSum (fun _ => T) (fun r => W z r*F z a r)) =
        (T : ℂ)^m*(∑ x ∈ support, f x) := by
    simp_rw [← rectangleSum_mul_left,← rectangleSum_finsetSum]
    have he : rectangleSum (fun _ => T)
        (fun r => ∑ z ∈ zs, ∑ a ∈ as, c z a*(W z r*F z a r)) =
        rectangleSum (m := m) (fun _ => T) (fun _ => ∑ x ∈ support, f x) := by
      apply rectangleSum_congr_of_lt
      intro r hr
      calc
        _ = ∑ z ∈ zs, f (z+shift r) := sum_congr rfl fun z hz => (hExpand z hz r hr).symm
        _ = _ := sum_translate_supported support zs f hf (shift r) (hcover r hr)
    rw [he,rectangleSum_full_const]
  apply largeRectangle_from_Abel ht hT hH hL hR (by positivity) zs as c hc W hW F hsize
  rw [hA,norm_mul,norm_pow,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hscale.le,← div_eq_inv_mul] at hlarge
  simpa only [mul_comm] using (le_div_iff₀ hscale).mp hlarge

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def lowWordPhase {n : ℕ} (letters : List (SignedLetter n)) (s : Finset M.Index)
    (θ : M.Index → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i ∈ s, θ i*((M.wordPoint letters z).coord i : ℝ)

def shiftedWordInput {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ)
    (r : Fin m → ℕ) : Fin n → ℤ :=
  z+D (fun j => (r j : ℤ))

def residualWordWeight {n m : ℕ} (letters : List (SignedLetter n)) (s : Finset M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (w : (Fin n → ℝ) → ℂ)
    (t : ℝ) (z : Fin n → ℤ) (η : M.Index → ℝ) (r : Fin m → ℕ) : ℂ :=
  let y (i : Fin n) := ((shiftedWordInput D z r i : ℤ) : ℝ)/t
  w y*phase (∑ i ∈ s, (t^M.weight i*η i)*(M.wordPoint letters y).coord i)

theorem largeRectangle_word {n m q T : ℕ} [NeZero q] (hT₀ : 0 < T) {t H A R δ : ℝ}
    (ht : 0 < t) (hT : (T : ℝ) ≤ t) (hA : 0 < A) (hR : 0 < R) (hδ : 0 < δ)
    (letters : List (SignedLetter n)) (low high : Finset M.Index) (θ : M.Index → ℝ)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (w : (Fin n → ℝ) → ℂ)
    (hθ : ∀ i ∈ high, t^M.weight i*distanceToInteger ((q : ℝ)*θ i) ≤ H)
    (support zs : Finset (Fin n → ℤ))
    (hw : ∀ z ∉ support, w (fun k => (z k : ℝ)/t) = 0)
    (hcover : ∀ r : Fin m → ℕ, (∀ j, r j < T) → ∀ x ∈ support,
      x-D (fun j => (r j : ℤ)) ∈ zs)
    (hW : ∀ z ∈ zs, ∀ η : M.Index → ℝ, (∀ i ∈ high, t^M.weight i*|η i| ≤ H) →
      AbelWeightBound T t⁻¹ (M.residualWordWeight letters high D w t z η) A)
    (hsize : (zs.card : ℝ) ≤ R)
    (hlarge : δ ≤ ‖((t : ℂ)^n)⁻¹*∑ x ∈ support, w (fun k => (x k : ℝ)/t)*
      phase (M.lowWordPhase letters low θ x+M.lowWordPhase letters high θ x)‖) :
    ∃ z ∈ zs, ∃ a : Fin m → ZMod q, ∃ u : Fin m → ℕ, (∀ i, u i ≤ T) ∧
      ((T : ℝ)^m*t^n*δ)/(2*R*(q : ℝ)^m*(2 : ℝ)^m*A) ≤
        ‖rectangleSum u (fun r => finiteCoordinateCharacter a (fun k => ((r k : ℕ) : ZMod q))*
          phase (M.lowWordPhase letters low θ (shiftedWordInput D z r)))‖ := by
  classical
  have hrows (z : Fin n → ℤ) := M.splitHigher_word letters z D high θ ht hθ
  choose p η c hp hη hc hℓ hsplit using hrows
  let W (z : Fin n → ℤ) := M.residualWordWeight letters high D w t z (η z)
  let F (z : Fin n → ℤ) (a : Fin m → ZMod q) (r : Fin m → ℕ) :=
    finiteCoordinateCharacter a (fun k => ((r k : ℕ) : ZMod q))*
      phase (M.lowWordPhase letters low θ (shiftedWordInput D z r))
  let f (x : Fin n → ℤ) := w (fun k => (x k : ℝ)/t)*
    phase (M.lowWordPhase letters low θ x+M.lowWordPhase letters high θ x)
  have he (z : Fin n → ℤ) (_ : z ∈ zs) (r : Fin m → ℕ) (_ : ∀ i, r i < T) :
      f (shiftedWordInput D z r) = ∑ a, c z a*(W z r*F z a r) := by
    simp only [f,phase_add]
    have hphase := hsplit z (fun j => (r j : ℤ))
    change phase (M.lowWordPhase letters high θ (shiftedWordInput D z r)) = _ at hphase
    rw [hphase]
    simp only [W,residualWordWeight,F,Int.cast_natCast,shiftedWordInput]
    rw [sum_mul,mul_sum,mul_sum]
    exact sum_congr rfl fun a _ => by ring
  obtain ⟨z,hz,a,_,u,hu,hbound⟩ := largeRectangle_of_translated_expansion hT₀ ht hT hA
    (pow_pos (by exact_mod_cast NeZero.pos q : 0 < (q : ℝ)) m) hR hδ (pow_pos ht n)
    support zs univ f (fun x hx => by simp [f,hw x hx])
    (fun r => D (fun j => (r j : ℤ))) hcover c (fun z _ => hℓ z)
    W (fun z hz => hW z hz (η z) (hη z)) F hsize he
    (by simpa only [f,Complex.ofReal_pow] using hlarge)
  exact ⟨z,hz,a,u,hu,hbound⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset ContinuousMultilinearMap
open scoped ContDiff Topology
namespace NilpotentActions

def AbelSmoothBound {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin m → ℝ) → F) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ m, ∀ x : Fin m → ℝ,
    (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → ‖iteratedFDeriv ℝ k f x‖ ≤ C

def WordDerivativeBound {n : ℕ} (m : ℕ) (w : (Fin n → ℝ) → ℂ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ C

theorem WordDerivativeBound.mono_order {n m m' : ℕ} {w : (Fin n → ℝ) → ℂ} {C : ℝ}
    (h : WordDerivativeBound m' w C) (hm : m ≤ m') : WordDerivativeBound m w C :=
  ⟨h.1,fun k hk => h.2 k (hk.trans hm)⟩

theorem WordDerivativeBound.norm_le {n m : ℕ} {w : (Fin n → ℝ) → ℂ} {C : ℝ}
    (h : WordDerivativeBound m w C) (x : Fin n → ℝ) : ‖w x‖ ≤ C := by
  simpa using h.2 0 (Nat.zero_le m) x

theorem exists_wordDerivativeBound {n : ℕ} (m : ℕ) {w : (Fin n → ℝ) → ℂ}
    (hw : ContDiff ℝ ∞ w) {B : ℝ} (hs : ∀ x, (∃ k, B < |x k|) → w x = 0) :
    ∃ C ≥ 1, WordDerivativeBound m w C := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQclosed : IsClosed Q := isClosed_set_pi fun _ _ => isClosed_Icc
  have hSupport : Function.support w ⊆ Q := by
    intro x hx
    by_contra h
    apply hx
    apply hs
    by_contra! hh
    exact h fun i _ => abs_le.mp (hh i)
  have hCompact : HasCompactSupport w :=
    hQ.of_isClosed_subset isClosed_closure (closure_minimal hSupport hQclosed)
  obtain ⟨C,_,hC⟩ := hCompact.exists_bound_iteratedFDeriv hw m
  exact ⟨max 1 C,le_max_left _ _,hw,fun k hk x => (hC k hk x).trans (le_max_right _ _)⟩

def abelTailLinear (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun j => ContinuousLinearMap.proj j))

private theorem abelTailLinear_apply (m : ℕ) (x : Fin m → ℝ) :
    abelTailLinear m x = Fin.cons 0 x := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

private theorem norm_abelTailLinear_le (m : ℕ) : ‖abelTailLinear m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [abelTailLinear_apply,one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  exact Fin.cases (by simp) fun j => by simpa using norm_le_pi_norm x j

def abelHeadLinear (m : ℕ) : ℝ →L[ℝ] (Fin (m+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0))

private theorem abelHeadLinear_apply (m : ℕ) (v : ℝ) :
    abelHeadLinear m v = Fin.cons v 0 := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

private theorem norm_abelHeadLinear_one_le (m : ℕ) : ‖abelHeadLinear m 1‖ ≤ 1 := by
  rw [abelHeadLinear_apply,pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
  exact Fin.cases (by simp) fun j => by simp

private theorem abelCons_mem_box {m : ℕ} {x : Fin m → ℝ} {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, Fin.cons (α := fun _ => ℝ) v x i ∈ Set.Icc (0 : ℝ) 1 :=
  Fin.cases (by simpa using hv) fun i => by simpa using hx i

private theorem abelCons_eq_affine {m : ℕ} (v : ℝ) (x : Fin m → ℝ) :
    Fin.cons (α := fun _ => ℝ) v x = abelTailLinear m x+Fin.cons v 0 := by
  rw [abelTailLinear_apply]
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

private theorem contDiff_abelCons {m : ℕ} (v : ℝ) :
    ContDiff ℝ ∞ (fun x : Fin m → ℝ => Fin.cons (α := fun _ => ℝ) v x) := by
  rw [funext (abelCons_eq_affine (m := m) v)]
  exact (abelTailLinear m).contDiff.add contDiff_const

private theorem iteratedFDeriv_abelCons {m : ℕ} {f : (Fin (m+1) → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (v : ℝ) (x : Fin m → ℝ) :
    iteratedFDeriv ℝ k (fun x => f (Fin.cons v x)) x =
      (iteratedFDeriv ℝ k f (Fin.cons v x)).compContinuousLinearMap (fun _ => abelTailLinear m) := by
  let g := fun z : Fin (m+1) → ℝ => f (z+Fin.cons v 0)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have he := (abelTailLinear m).iteratedFDeriv_comp_right hg x (i := k) (by exact_mod_cast le_top)
  change iteratedFDeriv ℝ k (fun y => f (abelTailLinear m y+Fin.cons v 0)) x =
    (iteratedFDeriv ℝ k (fun z => f (z+Fin.cons v 0)) (abelTailLinear m x)).compContinuousLinearMap _ at he
  rw [iteratedFDeriv_comp_add_right] at he
  have hF : (fun y : Fin m → ℝ => f (Fin.cons v y)) =
      fun y => f (abelTailLinear m y+Fin.cons v 0) :=
    funext fun y => congrArg f (abelCons_eq_affine v y)
  rw [hF,abelCons_eq_affine v x]
  exact he

private theorem abelComp_norm_le {m k : ℕ} (g : (Fin (m+1) → ℝ) [×k]→L[ℝ] ℂ) :
    ‖g.compContinuousLinearMap (fun _ => abelTailLinear m)‖ ≤ ‖g‖ := by
  apply (norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
    norm_abelTailLinear_le m)

private theorem AbelSmoothBound.slice {m : ℕ} {f : (Fin (m+1) → ℝ) → ℂ} {C : ℝ}
    (hf : AbelSmoothBound f C) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    AbelSmoothBound (fun x : Fin m → ℝ => f (Fin.cons v x)) C := by
  refine ⟨hf.1.comp (contDiff_abelCons v),fun k hk x hx => ?_⟩
  rw [iteratedFDeriv_abelCons hf.1]
  exact (abelComp_norm_le _).trans (hf.2 k (by omega) _ (abelCons_mem_box hv hx))

private theorem AbelSmoothBound.sliceDiff {m : ℕ} {f : (Fin (m+1) → ℝ) → ℂ} {C u v : ℝ}
    (hf : AbelSmoothBound f C) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    AbelSmoothBound (fun x : Fin m → ℝ => f (Fin.cons v x)-f (Fin.cons u x)) (C*(v-u)) := by
  have hfv := hf.1.comp (contDiff_abelCons (m := m) v)
  have hfu := hf.1.comp (contDiff_abelCons (m := m) u)
  refine ⟨hfv.sub hfu,fun k hk x hx => ?_⟩
  let D (s : ℝ) := iteratedFDeriv ℝ k f (Fin.cons s x)
  have hpath (s : ℝ) : Fin.cons (α := fun _ => ℝ) s x = abelHeadLinear m s+Fin.cons 0 x := by
    rw [abelHeadLinear_apply]
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  have hd (s : ℝ) : HasDerivAt D
      (fderiv ℝ (iteratedFDeriv ℝ k f) (Fin.cons s x) (abelHeadLinear m 1)) s := by
    have hF : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (Fin.cons s x) :=
      (hf.1.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt
    have hC : HasDerivAt (fun s => Fin.cons s x) (abelHeadLinear m 1) s := by
      rw [funext hpath]
      exact (abelHeadLinear m).hasDerivAt.add_const _
    exact hF.hasFDerivAt.comp_hasDerivAt s hC
  have hb (s : ℝ) (hs : s ∈ Set.Ico u v) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k f) (Fin.cons s x) (abelHeadLinear m 1)‖ ≤ C := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_fderiv_iteratedFDeriv]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_abelHeadLinear_one_le m)).trans
      (hf.2 (k+1) (by omega) _ (abelCons_mem_box ⟨hu.trans hs.1,hs.2.le.trans hv⟩ hx))
  have hD : ‖D v-D u‖ ≤ C*(v-u) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt) hb v ⟨huv,le_rfl⟩
  change ‖iteratedFDeriv ℝ k ((fun y => f (Fin.cons v y))-(fun y => f (Fin.cons u y))) x‖ ≤ _
  have hkTop : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top k).le
  have hv' : ContDiffAt ℝ k (fun y => f (Fin.cons v y)) x := (hfv.of_le hkTop).contDiffAt
  have hu' : ContDiffAt ℝ k (fun y => f (Fin.cons u y)) x := (hfu.of_le hkTop).contDiffAt
  rw [iteratedFDeriv_sub_apply hv' hu',
    iteratedFDeriv_abelCons hf.1,iteratedFDeriv_abelCons hf.1]
  have he : (D v).compContinuousLinearMap (fun _ => abelTailLinear m)-
      (D u).compContinuousLinearMap (fun _ => abelTailLinear m) =
      (D v-D u).compContinuousLinearMap (fun _ => abelTailLinear m) := by
    ext y
    rfl
  rw [he]
  exact (abelComp_norm_le _).trans hD

theorem AbelSmoothBound.sample {m T : ℕ} {t C : ℝ} (ht : 0 < t) (hT : (T : ℝ) ≤ t)
    {f : (Fin m → ℝ) → ℂ} (hf : AbelSmoothBound f C) :
    AbelWeightBound T t⁻¹ (fun r => f (fun i => (r i : ℝ)/t)) C := by
  have hGrid (j : ℕ) (hj : j ≤ T) : (j : ℝ)/t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one₀ ht).mpr ((Nat.cast_le.mpr hj).trans hT)⟩
  induction m generalizing C with
  | zero =>
    change ‖f (fun i => ((Fin.elim0 i : ℕ) : ℝ)/t)‖ ≤ C
    have he := hf.2 0 le_rfl (fun i => ((Fin.elim0 i : ℕ) : ℝ)/t) fun i => Fin.elim0 i
    simpa only [norm_iteratedFDeriv_zero] using he
  | succ m ih =>
    have hcons (v : ℕ) (r : Fin m → ℕ) :
        (fun i => (Fin.cons (α := fun _ => ℕ) v r i : ℝ)/t) =
          Fin.cons (α := fun _ => ℝ) ((v : ℝ)/t) (fun i => (r i : ℝ)/t) := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    constructor
    · change AbelWeightBound T t⁻¹ (fun r => f
        (fun i => (Fin.cons (α := fun _ => ℕ) (T-1) r i : ℝ)/t)) C
      simpa only [hcons] using ih (hf.slice (hGrid (T-1) (Nat.sub_le _ _)))
    · intro j hj
      have hj₀ := hGrid j (by omega)
      have hj₁ := hGrid (j+1) (by omega)
      have huv : (j : ℝ)/t ≤ ((j+1 : ℕ) : ℝ)/t := by gcongr; omega
      have he := ih (hf.sliceDiff hj₀.1 hj₁.2 huv)
      have hstep : ((j+1 : ℕ) : ℝ)/t-(j : ℝ)/t = t⁻¹ := by
        push_cast
        rw [← sub_div,add_sub_cancel_left,one_div]
      rw [hstep] at he
      change AbelWeightBound T t⁻¹ (fun r =>
        f (fun i => (Fin.cons (α := fun _ => ℕ) (j+1) r i : ℝ)/t)-
          f (fun i => (Fin.cons (α := fun _ => ℕ) j r i : ℝ)/t)) (C*t⁻¹)
      simpa only [hcons] using he

def phaseDerivativeFactor : ℂ := Complex.I*(2*(Real.pi : ℂ))

private theorem phase_eq_exp (x : ℝ) : phase x = Complex.exp (phaseDerivativeFactor*(x : ℂ)) := by
  unfold phase phaseDerivativeFactor
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]

theorem contDiff_phase : ContDiff ℝ ∞ phase := by
  rw [show phase = (fun x : ℝ => Complex.exp (phaseDerivativeFactor*(x : ℂ))) from funext phase_eq_exp]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem norm_iteratedFDeriv_phase (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k phase x‖ = ‖phaseDerivativeFactor‖^k := by
  have hDer (x : ℝ) : HasDerivAt phase (phaseDerivativeFactor*phase x) x := by
    have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have h₂ := (h₁.const_mul phaseDerivativeFactor).cexp
    simpa only [← phase_eq_exp,mul_one,mul_comm (phase x)] using h₂
  have he (n : ℕ) : iteratedDeriv n phase = fun x => phaseDerivativeFactor^n*phase x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext x
      have h := ((hDer x).const_mul (phaseDerivativeFactor^n)).deriv
      rw [h,pow_succ,mul_assoc]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he,norm_mul,norm_pow,norm_phase,mul_one]

set_option maxHeartbeats 500000 in
theorem mul_phase_abelSmoothBound {m : ℕ} {W : (Fin m → ℝ) → ℂ} {s : (Fin m → ℝ) → ℝ}
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hW : AbelSmoothBound W C) (hs : ContDiff ℝ ∞ s)
    (hBound : ∀ k, 1 ≤ k → k ≤ m → ∀ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      ‖iteratedFDeriv ℝ k s x‖ ≤ D) :
    AbelSmoothBound (fun x => W x*phase (s x))
      (C*((m.factorial : ℝ)*(max 1 ‖phaseDerivativeFactor‖)^m*D^m)*(2 : ℝ)^m) := by
  let Q := max 1 ‖phaseDerivativeFactor‖
  have hQ : 1 ≤ Q := le_max_left _ _
  let P := (m.factorial : ℝ)*Q^m*D^m
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPdiff := contDiff_phase.comp hs
  refine ⟨hW.1.mul hPdiff,fun k hk x hx => ?_⟩
  have hInner (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i (phase ∘ s) x‖ ≤ P := by
    have he := norm_iteratedFDeriv_comp_le contDiff_phase hs (n := i)
      (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top)) x (C := Q^m) (D := D) (fun j hj => by
        rw [norm_iteratedFDeriv_phase]
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hQ (hj.trans hi))) (fun j hj hji =>
        (hBound j hj (hji.trans hi) x hx).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hj))
    refine he.trans ?_
    unfold P
    gcongr
  apply (norm_iteratedFDeriv_mul_le hW.1 hPdiff x (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).trans
  calc
    _ ≤ ∑ j ∈ range (k+1), ((k.choose j : ℕ) : ℝ)*(C*P) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hw' := hW.2 j (hj'.trans hk) x hx
      have hp' := hInner (k-j) ((Nat.sub_le _ _).trans hk)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hw' hp' (norm_nonneg _) hC) (by positivity)
    _ = C*P*(2 : ℝ)^k := by
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hC hP)

theorem uniform_abelSmoothBound_section {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set E} (hZ : IsCompact Z) {f : E × (Fin m → ℝ) → F} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ Z, AbelSmoothBound (fun x => f (z,x)) C := by
  classical
  let B : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hTop (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top k).le
  have hbd (k : ℕ) : ∃ C, ∀ p ∈ Z ×ˢ B, ‖iteratedFDeriv ℝ k f p‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hZ.prod hB).bddAbove_image ((hf.continuous_iteratedFDeriv (hTop k)).norm.continuousOn)
    exact ⟨C,fun p hp => hC ⟨p,hp,rfl⟩⟩
  choose L hL using hbd
  let C := 1+∑ k ∈ range (m+1), |L k|
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C,hC,fun z hz => ?_⟩
  refine ⟨hf.comp (contDiff_prodMk_right z),fun k hk x hx => ?_⟩
  let L₀ := ContinuousLinearMap.inr ℝ E (Fin m → ℝ)
  let g := fun p : E × (Fin m → ℝ) => f (p+(z,0))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hComp : (fun x => f (z,x)) = g ∘ L₀ := by
    funext x
    simp only [g,L₀,Function.comp_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
  rw [hComp,L₀.iteratedFDeriv_comp_right hg x (hTop k)]
  apply (norm_compContinuousLinearMap_le _ _).trans
  have hNorm : (∏ _j : Fin k, ‖L₀‖) ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
    ContinuousLinearMap.norm_inr_le_one ℝ E (Fin m → ℝ)
  refine (mul_le_of_le_one_right (norm_nonneg _) hNorm).trans ?_
  have he : iteratedFDeriv ℝ k g (L₀ x) = iteratedFDeriv ℝ k f (z,x) := by
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_right]
    simp [L₀]
  rw [he]
  have hx' : x ∈ B := fun j _ => hx j
  have hsum := single_le_sum (f := fun k => |L k|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  exact (hL k (z,x) ⟨hz,hx'⟩).trans ((le_abs_self _).trans (hsum.trans (by unfold C; linarith)))

theorem abelSmoothBound_scale_phase {m : ℕ} {W : (Fin m → ℝ) → ℂ} {s : (Fin m → ℝ) → ℝ}
    {C D H : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hW : AbelSmoothBound W C) (hs : AbelSmoothBound s D) :
    AbelSmoothBound (fun x => W x*phase (H*s x))
      ((C*((m.factorial : ℝ)*(max 1 ‖phaseDerivativeFactor‖)^m*D^m)*(2 : ℝ)^m)*H^m) := by
  have hDH : 1 ≤ D*H := one_le_mul_of_one_le_of_one_le hD hH
  have hscale : ContDiff ℝ ∞ (fun x => H*s x) := contDiff_const.mul hs.1
  have hderiv (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ m) (x : Fin m → ℝ)
      (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ k (fun x => H*s x) x‖ ≤ D*H := by
    change ‖iteratedFDeriv ℝ k (H • s) x‖ ≤ _
    have hTop : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top k).le
    rw [iteratedFDeriv_const_smul_apply (hs.1.of_le hTop).contDiffAt,norm_smul,Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left (hs.2 k hk x hx) (by linarith)).trans_eq (mul_comm H D)
  convert mul_phase_abelSmoothBound (zero_le_one.trans hC) hDH hW hscale hderiv using 1
  rw [mul_pow]
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def realWordInput {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (z : Fin n → ℝ) (r : Fin m → ℝ) : Fin n → ℝ :=
  fun i => z i+∑ j : Fin m, r j*(D (Pi.single j 1) i : ℝ)

theorem realWordInput_abelSmoothBound {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ E ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w C →
      ∀ z : Fin n → ℝ, AbelSmoothBound (fun r => w (realWordInput D z r)) E := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi (fun i => ∑ j : Fin m,
      (D (Pi.single j 1) i : ℝ) • ContinuousLinearMap.proj j)
  let H := max 1 ‖L‖
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨C*H^m,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hH),?_⟩
  intro w hw z
  let g := fun x : Fin n → ℝ => w (x+z)
  have hg : ContDiff ℝ ∞ g := hw.1.comp (contDiff_id.add contDiff_const)
  have hEq : (fun r => w (realWordInput D z r)) = g ∘ L := by
    funext r
    apply congrArg w
    funext i
    simp [realWordInput,L,add_comm,mul_comm]
  rw [hEq]
  refine ⟨hg.comp L.contDiff,fun k hk x _ => ?_⟩
  rw [L.iteratedFDeriv_comp_right hg x (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))]
  apply (norm_compContinuousLinearMap_le _ _).trans
  have hg' : ‖iteratedFDeriv ℝ k g (L x)‖ ≤ C := by
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_right]
    exact hw.2 k hk _
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul hg' ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ hH hk)) (by positivity) (zero_le_one.trans hC)

theorem realWordInput_sample {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (z : Fin n → ℤ) (t : ℝ) (r : Fin m → ℕ) :
    realWordInput D (fun i => (z i : ℝ)/t) (fun j => (r j : ℝ)/t) =
      fun i => (shiftedWordInput D z r i : ℝ)/t := by
  funext i
  unfold realWordInput shiftedWordInput
  change (z i : ℝ)/t+_ = ((z i+D (fun j => (r j : ℤ)) i : ℤ) : ℝ)/t
  rw [linearMap_apply_integer_box D (fun j => (r j : ℤ)) i]
  push_cast
  rw [add_div,sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem contDiff_realWordInput {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × (Fin m → ℝ) => realWordInput D p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold realWordInput
  have h₁ : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × (Fin m → ℝ) => p.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst
  apply h₁.add
  apply ContDiff.sum
  intro j _
  have hj : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × (Fin m → ℝ) => p.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin m => ℝ) j).comp contDiff_snd
  exact hj.mul contDiff_const

theorem contDiff_wordCoordinate {n : ℕ} (letters : List (SignedLetter n)) (i : M.Index) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ => (M.wordPoint letters x).coord i) := by
  simp_rw [← M.eval_wordPolynomial letters, MvPolynomial.eval₂_eq]
  exact ContDiff.sum fun m _ => contDiff_const.mul
    (contDiff_prod fun j _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) j).pow (m j))

theorem residualWordWeight_uniformBound {n m : ℕ} (letters : List (SignedLetter n))
    (high : Finset M.Index) (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (B : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w C₀ →
      ∀ {T : ℕ} {t H : ℝ}, 0 < t → (T : ℝ) ≤ t → 1 ≤ H →
      ∀ (z : Fin n → ℤ) (η : M.Index → ℝ), (∀ j, |(z j : ℝ)/t| ≤ B) →
      (∀ i ∈ high, t^M.weight i*|η i| ≤ H) →
      AbelWeightBound T t⁻¹ (M.residualWordWeight letters high D w t z η) (A*H^m) := by
  classical
  letI := M.finiteIndex
  let Z : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  let U : Set (M.Index → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hZ : IsCompact Z := isCompact_univ_pi fun _ => isCompact_Icc
  have hU : IsCompact U := isCompact_univ_pi fun _ => isCompact_Icc
  let S (p : ((Fin n → ℝ) × (M.Index → ℝ)) × (Fin m → ℝ)) :=
    ∑ i ∈ high, p.1.2 i*(M.wordPoint letters (realWordInput D p.1.1 p.2)).coord i
  have hS : ContDiff ℝ ∞ S := by
    unfold S
    apply ContDiff.sum
    intro i _
    have hi : ContDiff ℝ ∞ (fun p : ((Fin n → ℝ) × (M.Index → ℝ)) × (Fin m → ℝ) => p.1.2 i) :=
      (contDiff_apply ℝ (fun _ : M.Index => ℝ) i).comp (contDiff_snd.comp contDiff_fst)
    have hArg : ContDiff ℝ ∞ (fun p : ((Fin n → ℝ) × (M.Index → ℝ)) × (Fin m → ℝ) => (p.1.1,p.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    exact hi.mul ((M.contDiff_wordCoordinate letters i).comp ((contDiff_realWordInput D).comp hArg))
  obtain ⟨C,hC,hCW⟩ := realWordInput_abelSmoothBound D hC₀
  obtain ⟨E,hE,hES⟩ := uniform_abelSmoothBound_section (hZ.prod hU) hS
  let A := C*((m.factorial : ℝ)*(max 1 ‖phaseDerivativeFactor‖)^m*E^m)*(2 : ℝ)^m
  have hA : 1 ≤ A := by
    unfold A
    have hm : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (le_max_left _ _)))
          (one_le_pow₀ hE))) (one_le_pow₀ (by norm_num))
  refine ⟨A,hA,?_⟩
  intro w hw T t H ht hT hH z η hz hη
  let W (p : (Fin n → ℝ) × (Fin m → ℝ)) := w (realWordInput D p.1 p.2)
  let z' (i : Fin n) := (z i : ℝ)/t
  let ξ (i : M.Index) := if i ∈ high then t^M.weight i*η i/H else 0
  have hz' : z' ∈ Z := fun i _ => abs_le.mp (hz i)
  have hξ : ξ ∈ U := by
    intro i _
    by_cases hi : i ∈ high
    · change (if i ∈ high then t^M.weight i*η i/H else 0) ∈ Set.Icc (-1 : ℝ) 1
      rw [if_pos hi]
      apply abs_le.mp
      rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg ht.le _),abs_of_pos (zero_lt_one.trans_le hH)]
      exact (div_le_one₀ (zero_lt_one.trans_le hH)).mpr (hη i hi)
    · simp [ξ,hi]
  have hu := (abelSmoothBound_scale_phase hC hE hH (hCW hw z') (hES (z',ξ) ⟨hz',hξ⟩)).sample ht hT
  change AbelWeightBound T t⁻¹ (fun r => W (z',fun j => (r j : ℝ)/t)*
    phase (H*S ((z',ξ),fun j => (r j : ℝ)/t))) (A*H^m) at hu
  have he (r : Fin m → ℕ) :
      W (z',fun j => (r j : ℝ)/t)*phase (H*S ((z',ξ),fun j => (r j : ℝ)/t)) =
        M.residualWordWeight letters high D w t z η r := by
    unfold W S residualWordWeight
    rw [show realWordInput D z' (fun j => (r j : ℝ)/t) =
        (fun i => (shiftedWordInput D z r i : ℝ)/t) from realWordInput_sample D z t r]
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by
      simp only [ξ,if_pos hi]
      field_simp
  simpa only [he] using hu

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff
namespace NilpotentActions

def integerWordBox (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-⌈R⌉ : ℤ) ⌈R⌉)

theorem mem_integerWordBox {n : ℕ} {R : ℝ} {x : Fin n → ℤ} :
    x ∈ integerWordBox n R ↔ ∀ i, |(x i : ℝ)| ≤ (⌈R⌉ : ℤ) := by
  rw [integerWordBox,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [mem_Icc,abs_le]
  exact_mod_cast Iff.rfl

theorem card_integerWordBox_bound (n : ℕ) {A t : ℝ} (hA : 0 ≤ A) (ht : 1 ≤ t) :
    ((integerWordBox n (A*t)).card : ℝ) ≤ (2*A+3)^n*t^n := by
  rw [integerWordBox,Fintype.card_piFinset_const,Nat.cast_pow,← mul_pow,Int.card_Icc]
  have hCeil₀ : 0 ≤ ⌈A*t⌉ := by
    exact_mod_cast (mul_nonneg hA (zero_le_one.trans ht)).trans (Int.le_ceil (A*t))
  have hNonneg : 0 ≤ ⌈A*t⌉+1- -⌈A*t⌉ := by omega
  have hcast : ↑((⌈A*t⌉+1- -⌈A*t⌉ : ℤ).toNat) = (⌈A*t⌉ : ℝ)+1- -(⌈A*t⌉ : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hNonneg]
    push_cast
    rfl
  rw [hcast]
  apply pow_le_pow_left₀
  · have : (0 : ℝ) ≤ (⌈A*t⌉ : ℤ) := by exact_mod_cast hCeil₀
    linarith
  · nlinarith [Int.ceil_lt_add_one (A*t)]

def wordShiftWidth {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, |(D (Pi.single j 1) i : ℝ)|

theorem wordShiftWidth_nonneg {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    0 ≤ wordShiftWidth D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem wordShift_bound {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    {t : ℝ} (ht : 0 ≤ t) {r : Fin m → ℕ} (hr : ∀ j, (r j : ℝ) ≤ t) (i : Fin n) :
    |(D (fun j => (r j : ℤ)) i : ℝ)| ≤ wordShiftWidth D*t := by
  rw [linearMap_apply_integer_box D (fun j => (r j : ℤ)) i]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin m, |(D (Pi.single j 1) i : ℝ)| * t := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (r j)),mul_comm (r j : ℝ)]
      exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun i => ∑ j : Fin m, |(D (Pi.single j 1) i : ℝ)|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)) ht

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem largeRectangle {n m : ℕ} (letters : List (SignedLetter n)) (low high : Finset M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) {C₀ B : ℝ} (hC₀ : 1 ≤ C₀) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w C₀ →
      (∀ y : Fin n → ℝ, (∃ i, B < |y i|) → w y = 0) →
      ∀ {q T : ℕ} [NeZero q] {t H δ : ℝ}, 0 < T → (T : ℝ) ≤ t →
      1 ≤ H → (q : ℝ) ≤ H → 0 < δ → ∀ θ : M.Index → ℝ,
      (∀ i ∈ high, t^M.weight i*distanceToInteger ((q : ℝ)*θ i) ≤ H) →
      δ ≤ ‖((t : ℂ)^n)⁻¹*∑ x ∈ integerWordBox n (B*t), w (fun k => (x k : ℝ)/t)*
        phase (M.lowWordPhase letters low θ x+M.lowWordPhase letters high θ x)‖ →
      ∃ z : Fin n → ℤ, ∃ a : Fin m → ZMod q, ∃ u : Fin m → ℕ, (∀ i, u i ≤ T) ∧
        (T : ℝ)^m*δ/(C*H^(2*m)) ≤ ‖rectangleSum u (fun r =>
          finiteCoordinateCharacter a (fun k => ((r k : ℕ) : ZMod q))*
            phase (M.lowWordPhase letters low θ (shiftedWordInput D z r)))‖ := by
  classical
  let Q := B+wordShiftWidth D+1
  have hQ : 0 ≤ Q := by unfold Q; linarith [wordShiftWidth_nonneg D]
  obtain ⟨A,hA,hWeight⟩ := M.residualWordWeight_uniformBound letters high D hC₀ (Q+1)
  let C := 2*(2*Q+3)^n*(2 : ℝ)^m*A
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro w hw hSupport q T _ t H δ hT₀ hT hH hq hδ θ hθ hLarge
  have ht₁ : 1 ≤ t := (by exact_mod_cast (Nat.one_le_of_lt hT₀) : (1 : ℝ) ≤ T).trans hT
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  let zs := integerWordBox n (Q*t)
  have hzero (x : Fin n → ℤ) (hx : x ∉ integerWordBox n (B*t)) : w (fun k => (x k : ℝ)/t) = 0 := by
    apply hSupport
    rw [mem_integerWordBox] at hx
    push_neg at hx
    rcases hx with ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [abs_div,abs_of_pos ht]
    exact (lt_div_iff₀ ht).mpr ((Int.le_ceil _).trans_lt hi)
  have hcover (r : Fin m → ℕ) (hr : ∀ j, r j < T) (x : Fin n → ℤ)
      (hx : x ∈ integerWordBox n (B*t)) : x-D (fun j => (r j : ℤ)) ∈ zs := by
    apply mem_integerWordBox.mpr
    intro i
    change |((x i-D (fun j => (r j : ℤ)) i : ℤ) : ℝ)| ≤ _
    push_cast
    have hshift := wordShift_bound D ht.le (fun j => (by exact_mod_cast (hr j).le : (r j : ℝ) ≤ T).trans hT) i
    have hi := (mem_integerWordBox.mp hx) i
    have hn := (abs_sub _ _).trans (add_le_add hi hshift)
    exact hn.trans ((by dsimp [Q]; nlinarith [Int.ceil_lt_add_one (B*t)] : _ ≤ Q*t).trans (Int.le_ceil _))
  have hW (z : Fin n → ℤ) (hz : z ∈ zs) (η : M.Index → ℝ)
      (hη : ∀ i ∈ high, t^M.weight i*|η i| ≤ H) :
      AbelWeightBound T t⁻¹ (M.residualWordWeight letters high D w t z η) (A*H^m) := by
    apply hWeight hw ht hT hH z η _ hη
    intro i
    rw [abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    exact ((mem_integerWordBox.mp hz) i).trans (by nlinarith [Int.ceil_lt_add_one (Q*t)])
  let R := (2*Q+3)^n*t^n
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨z,_,a,u,hu,h⟩ := M.largeRectangle_word hT₀ ht hT (by positivity : 0 < A*H^m)
    hR hδ letters low high θ D w hθ _ zs hzero hcover hW (card_integerWordBox_bound n hQ ht₁) hLarge
  refine ⟨z,a,u,hu,?_⟩
  have htPow : (t : ℝ)^n ≠ 0 := pow_ne_zero _ ht.ne'
  have hden : (2*R*(q : ℝ)^m*(2 : ℝ)^m*(A*H^m)) ≤ (C*H^(2*m))*t^n := by
    unfold R C
    rw [show (2*m : ℕ) = m+m by omega,pow_add]
    calc
      _ ≤ 2*((2*Q+3)^n*t^n)*H^m*(2 : ℝ)^m*(A*H^m) := by gcongr
      _ = _ := by ring
  have hden₀ : 0 < 2*R*(q : ℝ)^m*(2 : ℝ)^m*(A*H^m) := by
    have : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    positivity
  have hEq : (T : ℝ)^m*δ/(C*H^(2*m)) =
      ((T : ℝ)^m*t^n*δ)/((C*H^(2*m))*t^n) := by
    have hHne : H ≠ 0 := (zero_lt_one.trans_le hH).ne'
    field_simp [htPow,hC.ne',hHne]
    <;> ring
  rw [hEq]
  exact (div_le_div_of_nonneg_left (by positivity) hden₀ hden).trans h

end GradedModel

end NilpotentActions
end

noncomputable section
namespace NilpotentActions

theorem inverseCutoffHeight_powerBound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ, 1 ≤ e ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      inverseCutoffHeight n η ≤ C*(η⁻¹)^e := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,1,le_rfl,fun η _ _ => ?_⟩
    simp [inverseCutoffHeight]
  | succ n ih =>
    obtain ⟨C,hC,e,he,hprev⟩ := ih
    let D := 1+C*2^e
    have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) (by positivity))
    let F := 200*(1+D)*D
    have hF : 1 ≤ F := by
      unfold F
      calc
        (1 : ℝ) = 1*(1+0)*1 := by norm_num
        _ ≤ _ := by gcongr <;> linarith
    refine ⟨F^(n+2),one_le_pow₀ hF,(2*e+1)*(n+2),Nat.mul_pos (by omega) (by omega),?_⟩
    intro η hη hη₁
    let x := η⁻¹
    have hx : 1 ≤ x := (one_le_inv₀ hη).mpr hη₁
    have hxe : 1 ≤ x^e := one_le_pow₀ hx
    let B : ℕ := max 1 ⌈inverseCutoffHeight n (η/2)⌉₊
    have hPrev : inverseCutoffHeight n (η/2) ≤ (C*2^e)*x^e := by
      have hh := hprev (η/2) (by positivity) (by linarith)
      refine hh.trans_eq ?_
      rw [inv_div,div_eq_mul_inv,mul_pow]
      unfold x
      ring
    have hCeil : (⌈inverseCutoffHeight n (η/2)⌉₊ : ℝ) ≤ D*x^e := by
      have hceil := Nat.ceil_lt_add_one (a := inverseCutoffHeight n (η/2))
      have hval : 0 ≤ inverseCutoffHeight n (η/2) := by
        cases n <;> simp only [inverseCutoffHeight] <;> positivity
      have hh := hceil hval
      unfold D
      calc
        _ ≤ (C*2^e)*x^e+1 := hh.le.trans (add_le_add hPrev le_rfl)
        _ ≤ (1+C*2^e)*x^e := by linarith
    have hB : (B : ℝ) ≤ D*x^e := by
      unfold B
      rw [Nat.cast_max,Nat.cast_one]
      exact max_le (one_le_mul_of_one_le_of_one_le hD hxe) hCeil
    have hB' : 1+(B : ℝ) ≤ (1+D)*x^e := by rw [add_mul,one_mul]; exact add_le_add hxe hB
    have hEst : 200*(1+(B : ℝ))*(B : ℝ)/η ≤ F*x^(2*e+1) := by
      rw [div_eq_mul_inv]
      change 200*(1+(B : ℝ))*(B : ℝ)*x ≤ _
      calc
        _ ≤ 200*((1+D)*x^e)*(D*x^e)*x := by gcongr
        _ = _ := by unfold F; rw [pow_succ,two_mul,pow_add]; ring
    change (200*(1+(B : ℝ))*(B : ℝ)/η)^(n+2) ≤ F^(n+2)*x^((2*e+1)*(n+2))
    exact (pow_le_pow_left₀ (by positivity) hEst _).trans_eq (by rw [mul_pow,← pow_mul])

theorem positiveDenom_of_cutoffAverage {T n : ℕ} (hT : 0 < T) {t η θ : ℝ}
    (ht : 0 ≤ t) (hscale : t ≤ 2*T) (heta : 0 < η) (heta₁ : η ≤ 1)
    (m : ℤ) (hm : m ≠ 0) (hcut : η ≤ cutoffAverage T n ((m : ℝ)*θ)) :
    ∃ a : ℤ, 1 ≤ a ∧ (a : ℝ) ≤ (m.natAbs : ℝ)*inverseCutoffHeight n η ∧
      t^(n+1)*distanceToInteger ((a : ℝ)*θ) ≤ 2^(n+1)*inverseCutoffHeight n η := by
  obtain ⟨a,ha,hsize,herr⟩ := cutoffAverage_inverse T n hT ((m : ℝ)*θ) heta heta₁ hcut
  have hm₁ : (1 : ℤ) ≤ m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hm₀ : (0 : ℝ) ≤ m.natAbs := by positivity
  refine ⟨(m.natAbs : ℤ)*a,by nlinarith,?_⟩
  push_cast only [Int.cast_mul,Int.cast_natCast]
  refine ⟨mul_le_mul_of_nonneg_left hsize hm₀,?_⟩
  have hdist : distanceToInteger ((m.natAbs : ℝ)*(a : ℝ)*θ) =
      distanceToInteger ((a : ℝ)*((m : ℝ)*θ)) := by
    by_cases hp : 0 ≤ m
    · have he : (m.natAbs : ℝ) = (m : ℝ) := by
        have hi : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hp
        simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) hi
      rw [he,show (m : ℝ)*(a : ℝ)*θ = (a : ℝ)*((m : ℝ)*θ) by ring]
    · have he : (m.natAbs : ℝ) = -(m : ℝ) := by
        have hi : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp)
        simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun k : ℤ => (k : ℝ)) hi
      rw [he,show -(m : ℝ)*(a : ℝ)*θ = -((a : ℝ)*((m : ℝ)*θ)) by ring,distanceToInteger_neg]
  rw [hdist]
  calc
    _ ≤ (2*(T : ℝ))^(n+1)*distanceToInteger ((a : ℝ)*((m : ℝ)*θ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hscale _) (abs_nonneg _)
    _ = 2^(n+1)*((T : ℝ)^(n+1)*distanceToInteger ((a : ℝ)*((m : ℝ)*θ))) := by
      rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left herr (by positivity)

def rectangularCutoffThreshold (K n : ℕ) (ρ : ℝ) : ℝ :=
  (ρ^(2^n)/(3 : ℝ)^(K*(2^n-1)))^((K : ℝ)⁻¹)

theorem rectangularCutoffThreshold_pos (K n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < rectangularCutoffThreshold K n ρ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem rectangularCutoffThreshold_pow {K : ℕ} (hK : 0 < K) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (rectangularCutoffThreshold K n ρ)^K = ρ^(2^n)/(3 : ℝ)^(K*(2^n-1)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold rectangularCutoffThreshold
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),inv_mul_cancel₀ hKr.ne',Real.rpow_one]

theorem rectangularCutoffThreshold_le_of_norm {K n T : ℕ} (hK : 0 < K) {ρ x A : ℝ}
    (hρ : 0 < ρ) (hρA : ρ ≤ A)
    (hA : A^(2^n) ≤ (3 : ℝ)^(K*(2^n-1))*(cutoffAverage T n x)^K) :
    rectangularCutoffThreshold K n ρ ≤ cutoffAverage T n x := by
  have hp : 0 < (3 : ℝ)^(K*(2^n-1)) := by positivity
  have hpow := pow_le_pow_left₀ hρ.le hρA (2^n)
  have hh := (div_le_iff₀ hp).mpr (hpow.trans (by simpa only [mul_comm] using hA))
  rw [← rectangularCutoffThreshold_pow hK n hρ] at hh
  exact (pow_le_pow_iff_left₀ (rectangularCutoffThreshold_pos K n hρ).le
    (cutoffAverage_nonneg T n x) hK.ne').mp hh

theorem individualDenom_of_rectangle {K n T : ℕ} (hK : 0 < K) (hT : 0 < T) {t ρ θ A : ℝ}
    (ht : 0 ≤ t) (hscale : t ≤ 2*T) (hρ : 0 < ρ) (hρA : ρ ≤ A)
    (m : ℤ) (hm : m ≠ 0)
    (hA : A^(2^n) ≤ (3 : ℝ)^(K*(2^n-1))*(cutoffAverage T n ((m : ℝ)*θ))^K) :
    ∃ a : ℤ, 1 ≤ a ∧ (a : ℝ) ≤ (m.natAbs : ℝ)*inverseCutoffHeight n (rectangularCutoffThreshold K n ρ) ∧
      t^(n+1)*distanceToInteger ((a : ℝ)*θ) ≤
        2^(n+1)*inverseCutoffHeight n (rectangularCutoffThreshold K n ρ) := by
  have hcut := rectangularCutoffThreshold_le_of_norm hK hρ hρA hA
  exact positiveDenom_of_cutoffAverage hT ht hscale (rectangularCutoffThreshold_pos K n hρ)
    (hcut.trans (cutoffAverage_le_one T n _)) m hm hcut

theorem rational_modulated_distance (q : ℤ) (hq : 0 < q) (β x : ℝ)
    (hβ : ∃ b : ℤ, (q : ℝ)*β = b) :
    distanceToInteger ((q : ℝ)*x) ≤ (q : ℝ)*distanceToInteger (β+x) := by
  obtain ⟨b,hb⟩ := hβ
  have h := distanceToInteger_int_mul_le q (β+x)
  have hqℝ : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [mul_add,hb,add_comm (b : ℝ),distanceToInteger_add_int,abs_of_pos hqℝ] at h
  exact h

theorem individualDenom_first_layer {T : ℕ} (hT : 0 < T) {t η θ β : ℝ}
    (ht : 0 ≤ t) (hscale : t ≤ 2*T) (hη : 0 < η)
    (m q : ℤ) (hm : m ≠ 0) (hq : 0 < q) (hβ : ∃ b : ℤ, (q : ℝ)*β = b)
    (hbig : η ≤ geometricCutoff T (β+(m : ℝ)*θ)) :
    ∃ a : ℤ, 1 ≤ a ∧ a = q*m.natAbs ∧
      t*distanceToInteger ((a : ℝ)*θ) ≤ 2*(q : ℝ)/η := by
  have hm₁ : (1 : ℤ) ≤ m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hqℝ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hTℝ : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨q*(m.natAbs : ℤ),by nlinarith,rfl,?_⟩
  have hmod := rational_modulated_distance q hq β ((m : ℝ)*θ) hβ
  have hbound := scale_mul_distance_le_of_cutoff hTℝ hη hbig
  push_cast only [Int.cast_mul,Int.cast_natCast]
  have hdist : distanceToInteger ((q : ℝ)*(m.natAbs : ℝ)*θ) =
      distanceToInteger ((q : ℝ)*((m : ℝ)*θ)) := by
    by_cases hp : 0 ≤ m
    · have hi : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hp
      have he : (m.natAbs : ℝ) = (m : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) hi
      rw [he,mul_assoc]
    · have hi : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp)
      have he : (m.natAbs : ℝ) = -(m : ℝ) := by
        simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun k : ℤ => (k : ℝ)) hi
      rw [he,show (q : ℝ)* -(m : ℝ)*θ = -((q : ℝ)*((m : ℝ)*θ)) by ring,distanceToInteger_neg]
  rw [hdist]
  calc
    _ ≤ (2*(T : ℝ))*distanceToInteger ((q : ℝ)*((m : ℝ)*θ)) :=
      mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
    _ ≤ (2*(T : ℝ))*((q : ℝ)*distanceToInteger (β+(m : ℝ)*θ)) :=
      mul_le_mul_of_nonneg_left hmod (by positivity)
    _ = (2*(q : ℝ))*((T : ℝ)*distanceToInteger (β+(m : ℝ)*θ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

end NilpotentActions
end

noncomputable section
namespace NilpotentActions

theorem rectangularCutoffThreshold_inv {K : ℕ} (hK : 0 < K) (a j : ℕ)
    {C H δ : ℝ} (hC : 0 < C) (hH : 0 < H) (hδ : 0 < δ) :
    (rectangularCutoffThreshold K a (δ/(C*H^(2*(j*K)))))⁻¹ =
      ((3 : ℝ)^(2^a-1)*C^((2^a : ℕ)/(K : ℝ)))*
        H^(2*j*2^a)*δ^(-((2^a : ℕ)/(K : ℝ))) := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have pow_root (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
      (x^m)^((K : ℝ)⁻¹) = x^((m : ℝ)/(K : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,div_eq_mul_inv]
  have hthree : (((3 : ℝ)^((K*(2^a-1)) : ℕ))^((K : ℝ)⁻¹)) = (3 : ℝ)^((2^a-1) : ℕ) := by
    rw [pow_root _ (by norm_num),Nat.cast_mul,mul_div_cancel_left₀ _ hk,Real.rpow_natCast]
  have hHpow : ((H^((2*(j*K))*2^a : ℕ))^((K : ℝ)⁻¹)) = H^((2*j*2^a) : ℕ) := by
    rw [pow_root _ hH.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
    <;> ring
  unfold rectangularCutoffThreshold
  rw [div_pow,mul_pow,← pow_mul,div_div,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    hthree,hHpow,pow_root _ hC.le,pow_root _ hδ.le,inv_div,Real.rpow_neg hδ.le,div_eq_mul_inv]
  ring

theorem rectangularCutoff_height_profile (a : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {K : ℕ}, 0 < K → ∀ j : ℕ, ∀ {C : ℝ}, 0 < C →
      ∃ C' > 0, ∀ {H δ : ℝ}, 1 ≤ H → 0 < δ →
      rectangularCutoffThreshold K a (δ/(C*H^(2*(j*K)))) ≤ 1 →
      inverseCutoffHeight a (rectangularCutoffThreshold K a (δ/(C*H^(2*(j*K))))) ≤
        C'*H^(2*j*2^a*e)*δ^(-((2^a*e : ℕ)/(K : ℝ))) := by
  obtain ⟨D,hD,e,he,hD'⟩ := inverseCutoffHeight_powerBound a
  refine ⟨e,he,?_⟩
  intro K hK j C hC
  let A := (3 : ℝ)^(2^a-1)*C^((2^a : ℕ)/(K : ℝ))
  refine ⟨D*A^e,by unfold A; positivity,?_⟩
  intro H δ hH hδ hη
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  let η := rectangularCutoffThreshold K a (δ/(C*H^(2*(j*K))))
  have hη₀ : 0 < η := rectangularCutoffThreshold_pos K a (by positivity)
  refine (hD' η hη₀ hη).trans_eq ?_
  rw [show η⁻¹ = _ from rectangularCutoffThreshold_inv hK a j hC hH₀ hδ,
    mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hδ.le]
  have heq : -((2^a : ℕ)/(K : ℝ))*(e : ℝ) = -((2^a*e : ℕ)/(K : ℝ)) := by
    push_cast
    ring
  rw [heq]
  unfold A
  ring

end NilpotentActions
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions
open GradedModel

def copyVariableIndex (j K : ℕ) : Fin K × Fin j ≃ Fin (j*K) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm K j))

theorem copyVariableIndex_val {j K : ℕ} (p : Fin K × Fin j) :
    (copyVariableIndex j K p).val = p.2.val+j*p.1.val := rfl

theorem copyMonomialSum_eq_rows (j K : ℕ) (r : Fin (j*K) → ℤ) :
    copyMonomialSum j K r = ∑ i : Fin K, ∏ k : Fin j, r (copyVariableIndex j K (i,k)) := by
  induction K with
  | zero => simp [copyMonomialSum]
  | succ K ih =>
    rw [copyMonomialSum,ih,Fin.sum_univ_castSucc]
    congr 1
    apply prod_congr rfl
    intro k _
    apply congrArg r
    apply Fin.ext
    simp [copyVariableIndex_val,Nat.add_comm]

theorem eval_linearInputPolynomial_int {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (r : Fin m → ℤ) (i : Fin n) :
    eval (fun k => (r k : ℝ)) (linearInputPolynomial D i) = (D r i : ℝ) := by
  rw [linearInputPolynomial,linearMap_apply_integer_box D r i]
  simp only [map_sum,map_mul,eval_C,eval_X,Int.cast_sum,Int.cast_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem finiteCoordinateCharacter_phase_sum {m q : ℕ} [NeZero q] (a : Fin m → ZMod q)
    (r : Fin m → ℤ) :
    finiteCoordinateCharacter a (fun i => (r i : ZMod q)) =
      phase (∑ i : Fin m, ((a i).val : ℝ)/(q : ℝ)*(r i : ℝ)) := by
  rw [phase_finite_sum]
  unfold finiteCoordinateCharacter
  apply prod_congr rfl
  intro i _
  have he : ((a i).val : ℝ)/(q : ℝ)*(r i : ℝ) =
      ((((a i).val : ℤ)*r i : ℤ) : ℝ)/(q : ℝ) := by push_cast; ring
  rw [he,phase_div_intCast]
  simp

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def translatedCoordinatePolynomial {n m : ℕ} (w : List (SignedLetter n)) (i : M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ) : MvPolynomial (Fin m) ℝ :=
  eval₂Hom C (fun a => C ((z a : ℤ) : ℝ)+linearInputPolynomial D a)
    (MvPolynomial.map (Int.castRingHom ℝ) (M.wordPolynomial w i))

theorem translatedCoordinatePolynomial_eval {n m : ℕ} (w : List (SignedLetter n)) (i : M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ) (r : Fin m → ℤ) :
    eval (fun k => (r k : ℝ)) (M.translatedCoordinatePolynomial w i D z) =
      ((M.wordPoint w (z+D r)).coord i : ℝ) := by
  unfold translatedCoordinatePolynomial
  have h := M.wordPoint_cast_int w (z+D r) (R := ℝ) i
  rw [h]
  rw [map_eval₂Hom]
  have hc : (eval (fun k => (r k : ℝ))).comp C = RingHom.id ℝ := by ext a; simp
  rw [hc]
  simp only [map_add,eval_C,eval_linearInputPolynomial_int]
  rw [show (fun a => (z a : ℝ)+(D r a : ℝ)) = fun a => (((z+D r) a : ℤ) : ℝ) by
    funext a; simp]
  change eval (fun a => (((z+D r) a : ℤ) : ℝ))
    (MvPolynomial.map (Int.castRingHom ℝ) (M.wordPolynomial w i)) = _
  rw [eval_map]
  exact M.eval_wordPolynomial w (fun a => (((z+D r) a : ℤ) : ℝ)) i

theorem translatedCoordinatePolynomial_degree_lower [M.AxisLaws] {n m : ℕ} (w : List (SignedLetter n)) (i : M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ) :
    (M.translatedCoordinatePolynomial w i D z-M.translatedCoordinatePolynomial w i D 0).totalDegree ≤
      M.weight i-1 := by
  simpa only [translatedCoordinatePolynomial,Pi.zero_apply,Int.cast_zero,map_zero,zero_add] using
    M.wordPolynomial_translated_degree w i D (fun a => (z a : ℝ))

open scoped Classical in
theorem translatedCoordinatePolynomial_zero_eq {n j K : ℕ} (w : List (SignedLetter n)) (i k : M.Index)
    (D : (Fin (j*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (c : ℤ)
    (h : ∀ r, (M.wordPoint w (D r)).coord k = if k = i then c*copyMonomialSum j K r else 0) :
    M.translatedCoordinatePolynomial w k D 0 = if k = i then
      C (c : ℝ)*∑ row : Fin K, ∏ col : Fin j, X (copyVariableIndex j K (row,col)) else 0 := by
  classical
  let ℤreal : Set ℝ := Set.range (fun x : ℤ => (x : ℝ))
  have hi : Function.Injective (fun x : ℤ => (x : ℝ)) := Int.cast_injective
  have hInf : ℤreal.Infinite := Set.infinite_range_of_injective hi
  apply funext_set (fun _ : Fin (j*K) => ℤreal) (fun _ => hInf)
  intro y hy
  have hy' (i : Fin (j*K)) : ∃ r : ℤ, (r : ℝ) = y i := hy i (Set.mem_univ i)
  choose r hr using hy'
  rw [← show (fun i => (r i : ℝ)) = y from funext hr, M.translatedCoordinatePolynomial_eval]
  rw [zero_add,h]
  by_cases he : k = i
  · rw [if_pos he,if_pos he]
    simp [copyMonomialSum_eq_rows,Int.cast_mul,Int.cast_sum,Int.cast_prod]
  · rw [if_neg he,if_neg he]
    simp

open PolynomialDifferences in
open scoped Classical in
theorem translatedWordPhase_polynomial [M.AxisLaws] {n j K : ℕ} (hj : 0 < j)
    (w : List (SignedLetter n)) (low : Finset M.Index) (i : M.Index) (hi : i ∈ low)
    (hwt : ∀ k ∈ low, M.weight k ≤ j) (θ : M.Index → ℝ) (c : ℤ)
    (D : (Fin (j*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ)
    (h : ∀ r k, k ∈ low →
      (M.wordPoint w (D r)).coord k = if k = i then c*copyMonomialSum j K r else 0) :
    ∃ p : MvPolynomial (Fin K × Fin j) ℝ, p.totalDegree ≤ j-1 ∧
      ∀ r : Fin K × Fin j → ℤ,
        M.lowWordPhase w low θ (z+D (r ∘ (copyVariableIndex j K).symm)) =
          eval (fun a => (r a : ℝ)) (p+∑ row : Fin K, C ((c : ℝ)*θ i)*rowMonomial row univ) := by
  let f k := M.translatedCoordinatePolynomial w k D z
  let f₀ k := M.translatedCoordinatePolynomial w k D 0
  let e := copyVariableIndex j K
  let R := ∑ k ∈ low, C (θ k)*(f k-f₀ k)
  let p := rename e.symm R
  have hR : R.totalDegree ≤ j-1 := by
    apply totalDegree_finsetSum_le
    intro k hk
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (M.translatedCoordinatePolynomial_degree_lower w k D z).trans
      (Nat.sub_le_sub_right (hwt k hk) 1)
  refine ⟨p,(totalDegree_rename_le _ _).trans hR,fun r => ?_⟩
  have h₀ : (∑ k ∈ low, C (θ k)*f₀ k) =
      C ((c : ℝ)*θ i)*∑ row : Fin K, ∏ col : Fin j, X (e (row,col)) := by
    rw [sum_eq_single i]
    · rw [show f₀ i = _ from (M.translatedCoordinatePolynomial_zero_eq w i i D c
        (fun r => h r i hi)).trans (if_pos rfl)]
      rw [← mul_assoc,← map_mul,mul_comm (θ i)]
    · intro k hk hki
      simp [f₀,M.translatedCoordinatePolynomial_zero_eq w i k D c (fun r => h r k hk),hki]
    · simp [hi]
  have hsum : (∑ k ∈ low, C (θ k)*f k) = R+∑ k ∈ low, C (θ k)*f₀ k := by
    simp only [R,mul_sub,sum_sub_distrib,sub_add_cancel]
  let a : Fin (j*K) → ℤ := r ∘ e.symm
  calc
    _ = eval (fun k => (a k : ℝ)) (∑ k ∈ low, C (θ k)*f k) := by
      simp only [lowWordPhase,map_sum,map_mul,eval_C,f,M.translatedCoordinatePolynomial_eval,a,e]
    _ = _ := by
      rw [hsum,h₀, map_add,map_add,show eval (fun k => (a k : ℝ)) R =
        eval (fun k => (r k : ℝ)) p from (eval_rename e.symm (fun k => (r k : ℝ)) R).symm]
      simp [rowMonomial,a,mul_sum]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem rectangleSum_eq_sum_piFinset {m : ℕ} (u : Fin m → ℕ) (f : (Fin m → ℕ) → ℂ) :
    rectangleSum u f = ∑ r ∈ Fintype.piFinset (fun i => range (u i)), f r := by
  induction m with
  | zero =>
    simp [rectangleSum]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    have he := Finset.filter_piFinset_eq_map_consEquiv
      (fun i => range (u i)) (fun _ => True)
    simp only [filter_true] at he
    rw [he,sum_map,sum_product]
    simp only [rectangleSum,ih]
    rfl

def toColumnFunction {X : Type*} : {n : ℕ} → ColumnTuple X n → Fin n → X
  | 0, _ => Fin.elim0
  | _+1, x => Fin.cons x.1 (toColumnFunction x.2)

def toColumnTuple {X : Type*} : {n : ℕ} → (Fin n → X) → ColumnTuple X n
  | 0, _ => PUnit.unit
  | _+1, x => (x 0,toColumnTuple (Fin.tail x))

def columnFunctionEquiv (X : Type*) (n : ℕ) : ColumnTuple X n ≃ (Fin n → X) where
  toFun := toColumnFunction
  invFun := toColumnTuple
  left_inv := by
    intro x
    induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih => simp [toColumnTuple,toColumnFunction,ih]
  right_inv := by
    intro x
    induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih => simp [toColumnTuple,toColumnFunction,ih]

theorem fillPhaseColumns_columnFunction {ι κ : Type*} [DecidableEq κ] {n : ℕ}
    (z : ι × κ → ℝ) (c : Fin n → κ) (hc : Function.Injective c)
    (x : ColumnTuple (ι → ℤ) n) (r : ι) (i : Fin n) :
    fillPhaseColumns z c x (r,c i) = (toColumnFunction x i r : ℝ) := by
  induction n generalizing z with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · clear ih
      have hkeep {m : ℕ} (b : ι × κ → ℝ) (c' : Fin m → κ) (y : ColumnTuple (ι → ℤ) m)
          (q : κ) (hq : ∀ j, q ≠ c' j) :
          fillPhaseColumns b c' y (r,q) = b (r,q) := by
        induction m generalizing b with
        | zero => rfl
        | succ m ih =>
          rw [fillPhaseColumns,ih _ _ _ (fun j => hq j.succ)]
          simp [putPhaseColumn,hq 0]
      change fillPhaseColumns (putPhaseColumn z (c 0) x.1) (fun j => c j.succ) x.2 (r,c 0) = _
      rw [hkeep _ _ _ _ (fun j h => Fin.succ_ne_zero j (hc h.symm))]
      simp [putPhaseColumn,toColumnFunction]
    · simpa only [fillPhaseColumns,toColumnFunction,Fin.cons_succ] using
        ih (putPhaseColumn z (c 0) x.1) (fun j => c j.succ)
          (fun a b h => Fin.succ_injective _ (hc h)) x.2 j

theorem columnTupleBox_card_aux {X : Type*} (B : Finset X) (n : ℕ) :
    (columnTupleBox B n).card = B.card^n := by
  induction n with
  | zero => simp [columnTupleBox]
  | succ n ih => simp [columnTupleBox,ih,pow_succ']

theorem columnTupleBox_mem_iff {X : Type*} (B : Finset X) {n : ℕ} (x : ColumnTuple X n) :
    x ∈ columnTupleBox B n ↔ ∀ i, toColumnFunction x i ∈ B := by
  induction n with
  | zero => simp [columnTupleBox,Subsingleton.elim x PUnit.unit]
  | succ n ih =>
    simp only [columnTupleBox,mem_product,Fin.forall_iff_succ,toColumnFunction,Fin.cons_zero,Fin.cons_succ,ih]

theorem columnTupleMask_indicators {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Fin n → Finset X) (x : ColumnTuple X n) :
    columnTupleMask (fun j y => if y ∈ B j then 1 else 0) x =
      if ∀ j, toColumnFunction x j ∈ B j then 1 else 0 := by
  classical
  induction n with
  | zero => simp [columnTupleMask]
  | succ n ih =>
    simp only [columnTupleMask,ih,Fin.forall_iff_succ,toColumnFunction,Fin.cons_zero,Fin.cons_succ]
    by_cases h₀ : x.1 ∈ B 0 <;> by_cases ht : ∀ i, toColumnFunction x.2 i ∈ B i.succ <;>
      simp [h₀,ht]

theorem rectangularBoxMean_sum_columns {X : Type*} [DecidableEq X] {n : ℕ}
    (B : Finset X) (E : Fin n → Finset X) (hE : ∀ i, E i ⊆ B)
    (P : (Fin n → X) → ℝ) :
    rectangularBoxMean ({()} : Finset Unit) B (fun i y => if y ∈ E i then 1 else 0)
        (fun _ => 1) (fun _ x => P (toColumnFunction x)) =
      ((B.card : ℂ)^n)⁻¹ * ∑ y ∈ Fintype.piFinset E, phase (P y) := by
  classical
  simp only [rectangularBoxMean,finiteMean,card_singleton,Nat.cast_one,inv_one,sum_singleton,
    one_mul,columnTupleBox_card_aux,Nat.cast_pow,columnTupleMask_indicators]
  congr 1
  simp_rw [apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  apply sum_equiv (columnFunctionEquiv X n)
  · intro x
    simp only [mem_filter,Fintype.mem_piFinset,columnTupleBox_mem_iff]
    change (∀ i, toColumnFunction x i ∈ B) ∧ (∀ i, toColumnFunction x i ∈ E i) ↔ _
    exact ⟨And.right,fun h => ⟨fun i => hE i (h i),h⟩⟩
  · intro x _
    rfl

theorem rectangleSum_eq_sum_integerColumns {m j K : ℕ} (e : Fin K × Fin j ≃ Fin m)
    (u : Fin m → ℕ) (f : (Fin m → ℕ) → ℂ) :
    rectangleSum u f = ∑ y ∈ Fintype.piFinset
        (fun c => Fintype.piFinset fun r => Icc (1 : ℤ) (u (e (r,c)))),
      f (fun i => (y (e.symm i).2 (e.symm i).1-1).toNat) := by
  classical
  rw [rectangleSum_eq_sum_piFinset]
  refine sum_bij (fun x _ c r => (x (e (r,c)) : ℤ)+1) ?_ ?_ ?_ ?_
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro c
    apply Fintype.mem_piFinset.mpr
    intro r
    have h := mem_range.mp (Fintype.mem_piFinset.mp hx (e (r,c)))
    rw [mem_Icc]
    omega
  · intro x _ y _ h
    funext i
    have h' := congrFun (congrFun h (e.symm i).2) (e.symm i).1
    rw [Prod.mk.eta,e.apply_symm_apply] at h'
    omega
  · intro y hy
    refine ⟨fun i => (y (e.symm i).2 (e.symm i).1-1).toNat,?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      have h := mem_Icc.mp (Fintype.mem_piFinset.mp
        (Fintype.mem_piFinset.mp hy (e.symm i).2) (e.symm i).1)
      change (1 : ℤ) ≤ y (e.symm i).2 (e.symm i).1 ∧
        y (e.symm i).2 (e.symm i).1 ≤ (u (e ((e.symm i).1,(e.symm i).2)) : ℤ) at h
      rw [Prod.mk.eta,e.apply_symm_apply] at h
      rw [mem_range]
      omega
    · funext c r
      simp only [e.symm_apply_apply]
      have h := (mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hy c) r)).1
      omega
  · intro x hx
    congr 1
    funext i
    simp

end NilpotentActions
end

noncomputable section
open Finset MvPolynomial
open NilpotentActions.PolynomialDifferences
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

open scoped Classical in
theorem translatedWordPhase_rectangle_linear {n K T q : ℕ} [NeZero q]
    (hK : 0 < K) (hT : 0 < T) (w : List (SignedLetter n)) (low : Finset M.Index)
    (i : M.Index) (hi : i ∈ low) (hwt : ∀ k ∈ low, M.weight k ≤ 1)
    (θ : M.Index → ℝ) (c : ℤ)
    (D : (Fin (1*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ)
    (h : ∀ r k, k ∈ low →
      (M.wordPoint w (D r)).coord k = if k = i then c*copyMonomialSum 1 K r else 0)
    (b : Fin (1*K) → ZMod q) (u : Fin (1*K) → ℕ) (hu : ∀ i, u i ≤ T)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hLarge : ρ ≤ ‖rectangleSum u (fun r => finiteCoordinateCharacter b (fun k => (r k : ZMod q))*
      phase (M.lowWordPhase w low θ (shiftedWordInput D z r)))‖/(T : ℝ)^(1*K)) :
    ∃ k : Fin (1*K), rectangularCutoffThreshold K 0 ρ ≤
      geometricCutoff T (((b k).val : ℝ)/(q : ℝ)+(c : ℝ)*θ i) := by
  let β (k : Fin (1*K)) := ((b k).val : ℝ)/(q : ℝ)
  let ξ (k : Fin (1*K)) := β k+(c : ℝ)*θ i
  let e := copyVariableIndex 1 K
  obtain ⟨p,hp,hpVal⟩ := M.translatedWordPhase_polynomial (by decide : 0 < 1)
    w low i hi hwt θ c D z h
  have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
  let zp := p.coeff 0
  have hphase (r : Fin (1*K) → ℕ) :
      M.lowWordPhase w low θ (shiftedWordInput D z r) =
        zp+∑ k : Fin (1*K), ((c : ℝ)*θ i)*(r k : ℝ) := by
    let w' (k : Fin K × Fin 1) : ℤ := r (e k)
    have hw' : w' ∘ e.symm = fun k => (r k : ℤ) := by
      funext k
      simp [w']
    rw [shiftedWordInput,← hw',hpVal w',heq]
    simp only [map_add,map_sum,map_mul,eval_C,rowMonomial,map_prod,eval_X,Fin.prod_univ_one]
    congr 1
    let e' := (Equiv.prodUnique (Fin K) (Fin 1)).symm.trans e
    apply Fintype.sum_equiv e'
    intro j
    simp [w',e',Equiv.prodUnique]
  have hs (r : Fin (1*K) → ℕ) :
      finiteCoordinateCharacter b (fun k => (r k : ZMod q))*
        phase (M.lowWordPhase w low θ (shiftedWordInput D z r)) =
      phase (zp+∑ k, ξ k*(r k : ℝ)) := by
    rw [hphase,show finiteCoordinateCharacter b (fun k => (r k : ZMod q)) =
        phase (∑ k, β k*(r k : ℝ)) by
      simpa only [Int.cast_natCast,β] using finiteCoordinateCharacter_phase_sum b (fun k => (r k : ℤ))]
    rw [← phase_add]
    congr 1
    simp only [ξ,add_mul,sum_add_distrib]
    abel
  simp_rw [hs] at hLarge
  rw [rectangleSum_eq_sum_piFinset] at hLarge
  have hprod :
      (∑ r ∈ Fintype.piFinset (fun k => range (u k)), phase (zp+∑ k, ξ k*(r k : ℝ))) =
        phase zp*∏ k, ∑ l ∈ range (u k), phase ((l : ℝ)*ξ k) := by
    simp_rw [phase_add,phase_finite_sum]
    rw [← mul_sum,prod_univ_sum]
    exact congrArg (phase zp * ·) (sum_congr rfl fun r _ => prod_congr rfl fun k _ => by rw [mul_comm])
  rw [hprod,norm_mul,norm_phase,one_mul,norm_prod,
    ← show (∏ _ : Fin (1*K), (T : ℝ)) = (T : ℝ)^(1*K) by simp,← prod_div_distrib] at hLarge
  have hcut : ρ ≤ ∏ k : Fin (1*K), geometricCutoff T (ξ k) :=
    hLarge.trans (prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
      simpa [geometricCutoff] using phase_interval_bound T (u k) (hu k) hT 0 (ξ k))
  let η := rectangularCutoffThreshold K 0 ρ
  have hη : η^K = ρ := by
    simpa [η] using rectangularCutoffThreshold_pow hK 0 hρ
  by_contra! hfail
  have hpos (k : Fin (1*K)) : 0 < geometricCutoff T (ξ k) := by
    unfold geometricCutoff
    split
    · norm_num
    · rename_i hn
      have ht : (0 : ℝ) < T := by exact_mod_cast hT
      have hd : 0 < distanceToInteger (ξ k) :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
      exact lt_min zero_lt_one (inv_pos.mpr (mul_pos ht hd))
  have hlt := prod_lt_prod_of_nonempty₀ (s := (univ : Finset (Fin (1*K))))
    (f := fun k => geometricCutoff T (ξ k)) (g := fun _ => η)
    (fun k _ => hpos k) (fun k _ => hfail k) (⟨⟨0,by simpa using hK⟩,mem_univ _⟩)
  rw [prod_const,card_univ,Fintype.card_fin] at hlt
  exact (not_lt_of_ge hcut) (hlt.trans_eq ((congrArg (fun n : ℕ => η^n) (Nat.one_mul K)).trans hη))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MvPolynomial
open NilpotentActions.PolynomialDifferences
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

open scoped Classical in
theorem translatedWordPhase_rectDifference {n K a T q : ℕ} [NeZero q] (ha : 0 < a) (hT : 0 < T)
    (w : List (SignedLetter n)) (low : Finset M.Index) (i : M.Index) (hi : i ∈ low)
    (hwt : ∀ k ∈ low, M.weight k ≤ a+1) (θ : M.Index → ℝ) (c : ℤ)
    (D : (Fin ((a+1)*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℤ)
    (h : ∀ r k, k ∈ low →
      (M.wordPoint w (D r)).coord k = if k = i then c*copyMonomialSum (a+1) K r else 0)
    (b : Fin ((a+1)*K) → ZMod q) (u : Fin ((a+1)*K) → ℕ) (hu : ∀ i, u i ≤ T) :
    (‖rectangleSum u (fun r => finiteCoordinateCharacter b (fun k => (r k : ZMod q))*
      phase (M.lowWordPhase w low θ (shiftedWordInput D z r)))‖/(T : ℝ)^((a+1)*K))^(2^a) ≤
      (3 : ℝ)^(K*(2^a-1))*(cutoffAverage T a ((c : ℝ)*θ i))^K := by
  let e := copyVariableIndex (a+1) K
  let β (k : Fin ((a+1)*K)) := ((b k).val : ℝ)/(q : ℝ)
  let E (j : Fin (a+1)) := Fintype.piFinset (fun k => Icc (1 : ℤ) (u (e (k,j))))
  let L : MvPolynomial (Fin K × Fin (a+1)) ℝ :=
    ∑ k, C (β k)*(X (e.symm k)-C 1)
  let z' := z-D (fun _ => 1)
  obtain ⟨p,hp,hpVal⟩ := M.translatedWordPhase_polynomial (Nat.succ_pos a)
    w low i hi hwt θ c D z' h
  have hL : L.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_C,max_eq_left (by omega)])
  have hP : (L+p).totalDegree ≤ a :=
    (totalDegree_add _ _).trans (max_le (hL.trans ha) (by simpa using hp))
  have hsub (j k) : Icc (1 : ℤ) (u (e (k,j))) ⊆ Icc (1 : ℤ) T := by
    intro x hx
    have hh := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨hh.1,hh.2.trans (by exact_mod_cast hu (e (k,j)))⟩
  have hE (j) : E j ⊆ columnBox K T :=
    fun y hy => Fintype.mem_piFinset.mpr fun k => hsub j k (Fintype.mem_piFinset.mp hy k)
  let P := L+p+∑ row : Fin K, C ((c : ℝ)*θ i)*rowMonomial row univ
  let F (y : Fin (a+1) → Fin K → ℤ) := eval (fun a => (y a.2 a.1 : ℝ)) P
  have hW := rectDifference hT ((c : ℝ)*θ i) (L+p) hP (fun _ _ => 1)
    (fun j k => u (e (k,j))) hsub
  dsimp only at hW
  have heval (x : ColumnTuple (Fin K → ℤ) (a+1)) :
      fillPhaseColumns (fun _ => 0) id x = fun a => (toColumnFunction x a.2 a.1 : ℝ) := by
    funext v
    exact fillPhaseColumns_columnFunction _ id Function.injective_id x v.1 v.2
  simp_rw [heval] at hW
  change ‖rectangularBoxMean ({()} : Finset Unit) (columnBox K T)
    (fun j y => if y ∈ E j then 1 else 0) (fun _ => 1) (fun _ x => F (toColumnFunction x))‖^
      (2^a) ≤ _ at hW
  rw [rectangularBoxMean_sum_columns _ _ hE,columnBox_card,Nat.cast_pow,← pow_mul,mul_comm K] at hW
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,← div_eq_inv_mul] at hW
  convert hW using 4
  rw [rectangleSum_eq_sum_integerColumns e]
  apply sum_congr rfl
  intro y hy
  let x (k : Fin K × Fin (a+1)) := y k.2 k.1
  let r (k : Fin ((a+1)*K)) := (x (e.symm k)-1).toNat
  have hr (k) : (r k : ℤ) = x (e.symm k)-1 := by
    apply Int.toNat_of_nonneg
    have hb := mem_Icc.mp (Fintype.mem_piFinset.mp
      (Fintype.mem_piFinset.mp hy (e.symm k).2) (e.symm k).1)
    exact sub_nonneg.mpr hb.1
  have hrℝ (k) : (r k : ℝ) = (x (e.symm k) : ℝ)-1 := by
    exact_mod_cast hr k
  have hinput : shiftedWordInput D z r = z'+D (x ∘ e.symm) := by
    rw [shiftedWordInput,show (fun k => (r k : ℤ)) = (x ∘ e.symm)-(fun _ => 1) from funext hr,map_sub]
    unfold z'
    abel
  change finiteCoordinateCharacter b (fun k => (r k : ZMod q))*
    phase (M.lowWordPhase w low θ (shiftedWordInput D z r)) = phase (F y)
  rw [show finiteCoordinateCharacter b (fun k => (r k : ZMod q)) =
      phase (∑ k, β k*(r k : ℝ)) by
    simpa only [Int.cast_natCast,Int.cast_natCast] using
      finiteCoordinateCharacter_phase_sum b (fun k => (r k : ℤ))]
  rw [hinput,hpVal x,← phase_add]
  congr 1
  simp only [F,P,L,map_add,map_sum,map_mul,map_sub,eval_C,eval_X,hrℝ,x]
  abel

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff
namespace NilpotentActions

def wordDecayBase (K : ℕ) (δ : ℝ) : ℝ := δ^(-(1/(K : ℝ)))

theorem one_le_wordDecayBase (K : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 ≤ wordDecayBase K δ :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ₁ (neg_nonpos.mpr (by positivity))

theorem wordDecayBase_pow (K E : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    wordDecayBase K δ ^ E = δ^(-((E : ℝ)/(K : ℝ))) := by
  unfold wordDecayBase
  rw [← Real.rpow_mul_natCast hδ]
  congr 1
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

open scoped Classical in
theorem individualDenom (a : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {K n : ℕ}, 0 < K →
      ∀ (letters : List (SignedLetter n)) (low high : Finset M.Index) (i : M.Index),
      i ∈ low → M.weight i = a+1 → (∀ k ∈ low, M.weight k ≤ a+1) →
      ∀ (c : ℤ), c ≠ 0 →
      ∀ (D : (Fin ((a+1)*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)),
      (∀ r k, k ∈ low →
        (M.wordPoint letters (D r)).coord k = if k = i then c*copyMonomialSum (a+1) K r else 0) →
      ∀ {C₀ B : ℝ}, 1 ≤ C₀ → 0 ≤ B →
      ∃ C ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound ((a+1)*K) w C₀ →
      (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
      ∀ {q : ℕ} [NeZero q] {t H δ : ℝ}, 1 ≤ t → 1 ≤ H → (q : ℝ) ≤ H →
      0 < δ → δ ≤ 1 → ∀ θ : M.Index → ℝ,
      (∀ k ∈ high, t^M.weight k*distanceToInteger ((q : ℝ)*θ k) ≤ H) →
      δ ≤ ‖((t : ℂ)^n)⁻¹*∑ x ∈ integerWordBox n (B*t), w (fun k => (x k : ℝ)/t)*
        phase (M.lowWordPhase letters low θ x+M.lowWordPhase letters high θ x)‖ →
      ∃ m : ℤ, 1 ≤ m ∧ (m : ℝ) ≤ C*H^E*(wordDecayBase K δ)^E ∧
        t^M.weight i*distanceToInteger ((m : ℝ)*θ i) ≤ C*H^E*(wordDecayBase K δ)^E := by
  obtain ⟨e,he,hprofile⟩ := rectangularCutoff_height_profile a
  let E := (2*(a+1)+1)*2^a*e
  have hE : 1 ≤ E := by
    unfold E
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) he
  refine ⟨E,hE,?_⟩
  intro K n hK letters low high i hi hwi hwt c hc D h W B hW hB
  obtain ⟨C₀,hC₀,hrect⟩ := M.largeRectangle letters low high D hW hB
  obtain ⟨C₁,hC₁,hbound⟩ := hprofile hK (a+1) hC₀
  let C₂ := C₀^((1 : ℝ)/(K : ℝ))
  let C := 1+c.natAbs+(2 : ℝ)*C₂+((c.natAbs : ℝ)+2^(a+1))*C₁
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  have hcn : 0 ≤ (c.natAbs : ℝ) := Nat.cast_nonneg _
  have hp2 : 0 ≤ (2 : ℝ)^(a+1) := by positivity
  have hterms : 0 ≤ ((c.natAbs : ℝ)+2^(a+1))*C₁ := mul_nonneg (add_nonneg hcn hp2) hC₁.le
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro w hw hs q _ t H δ ht hH hq hδ hδ₁ θ hHigh hLarge
  let T := ⌊t⌋₊
  have hT : (T : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
  have hT₀ : 0 < T := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by simpa using ht)
  have htBound : t ≤ (T : ℝ)+1 := (Nat.lt_floor_add_one t).le
  have hscale : t ≤ 2*(T : ℝ) := by
    have hh : (1 : ℝ) ≤ T := by exact_mod_cast hT₀
    linarith
  let ρ := δ/(C₀*H^(2*((a+1)*K)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨z,b,u,hu,hr⟩ := hrect hw hs hT₀ hT hH hq hδ θ hHigh hLarge
  let S := rectangleSum u (fun r => finiteCoordinateCharacter b (fun k => (r k : ZMod q))*
      phase (M.lowWordPhase letters low θ (shiftedWordInput D z r)))
  have hS : ρ ≤ ‖S‖/(T : ℝ)^((a+1)*K) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (show ρ*(T : ℝ)^((a+1)*K) = (T : ℝ)^((a+1)*K)*δ/(C₀*H^(2*((a+1)*K))) by
      unfold ρ
      ring).le.trans hr
  let R := wordDecayBase K δ
  have hR : 1 ≤ R := one_le_wordDecayBase K hδ hδ₁
  by_cases hzero : a = 0
  · subst a
    obtain ⟨k,hk⟩ := M.translatedWordPhase_rectangle_linear hK hT₀ letters low i hi hwt θ c
      D z h b u hu hρ hS
    let β := ((b k).val : ℝ)/(q : ℝ)
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hβ : ∃ m : ℤ, ((q : ℤ) : ℝ)*β = m := by
      refine ⟨(b k).val,?_⟩
      dsimp [β]
      push_cast
      field_simp
    let η := rectangularCutoffThreshold K 0 ρ
    obtain ⟨m,hm,hm',herr⟩ := individualDenom_first_layer hT₀ (zero_le_one.trans ht) hscale
      (rectangularCutoffThreshold_pos K 0 hρ) c q hc (by exact_mod_cast NeZero.pos q) hβ hk
    have hη : η⁻¹ = C₂*H^2*R := by
      have hx := rectangularCutoffThreshold_inv hK 0 1 hC₀ (zero_lt_one.trans_le hH) hδ
      simpa [η,ρ,C₂,R,wordDecayBase] using hx
    have hE₃ : 3 ≤ E := by dsimp [E]; omega
    have hH' : H^3 ≤ H^E := pow_le_pow_right₀ hH hE₃
    have hR' : R ≤ R^E := by simpa only [pow_one] using pow_le_pow_right₀ hR hE
    refine ⟨m,hm,?_,?_⟩
    · rw [hm']
      simp only [Int.cast_mul,Int.cast_natCast]
      have hcC : (c.natAbs : ℝ) ≤ C := by unfold C; linarith
      have hHE : H ≤ H^E := by simpa only [pow_one] using pow_le_pow_right₀ hH hE
      calc
        _ ≤ C*H^E := by
          rw [mul_comm (q : ℝ)]
          exact mul_le_mul hcC (hq.trans hHE) (Nat.cast_nonneg _) (zero_le_one.trans hC)
        _ ≤ C*H^E*R^E := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
    · rw [hwi,pow_one]
      refine herr.trans ?_
      rw [div_eq_mul_inv,show rectangularCutoffThreshold K 0 ρ = η from rfl,hη]
      push_cast
      calc
        _ ≤ ((2*C₂)*H^3)*R := by
          rw [show ((2*C₂)*H^3)*R = 2*H*(C₂*H^2*R) by ring]
          gcongr
        _ ≤ C*H^E*R^E := by
          have : 2*C₂ ≤ C := by unfold C; linarith
          gcongr
  · have hW := M.translatedWordPhase_rectDifference (Nat.pos_of_ne_zero hzero)
      hT₀ letters low i hi hwt θ c D z h b u hu
    let η := rectangularCutoffThreshold K a ρ
    have hη : η ≤ cutoffAverage T a ((c : ℝ)*θ i) :=
      rectangularCutoffThreshold_le_of_norm hK hρ hS hW
    obtain ⟨m,hm,hm',herr⟩ := positiveDenom_of_cutoffAverage hT₀ (zero_le_one.trans ht) hscale
      (rectangularCutoffThreshold_pos K a hρ) (hη.trans (cutoffAverage_le_one _ _ _)) c hc hη
    have hcut := hbound hH hδ (hη.trans (cutoffAverage_le_one _ _ _))
    rw [← wordDecayBase_pow K (2^a*e) hδ.le] at hcut
    have hHE : 2*(a+1)*2^a*e ≤ E := by unfold E; gcongr; omega
    have hRE : 2^a*e ≤ E := by
      unfold E
      simpa only [one_mul] using Nat.mul_le_mul_right e
        (Nat.mul_le_mul_right (2^a) (show 1 ≤ 2*(a+1)+1 by omega))
    have hprod : inverseCutoffHeight a η ≤ C₁*H^E*R^E :=
      hcut.trans (by dsimp [R]; gcongr)
    refine ⟨m,hm,hm'.trans ?_,?_⟩
    · calc
        _ ≤ (c.natAbs : ℝ)*(C₁*H^E*R^E) := by gcongr
        _ = ((c.natAbs : ℝ)*C₁)*H^E*R^E := by ring
        _ ≤ C*H^E*R^E := by
          have : (c.natAbs : ℝ)*C₁ ≤ C := by
            have hh := mul_nonneg hp2 hC₁.le
            unfold C
            nlinarith
          gcongr
    · rw [hwi]
      refine herr.trans ?_
      calc
        _ ≤ (2 : ℝ)^(a+1)*(C₁*H^E*R^E) := by gcongr
        _ = ((2 : ℝ)^(a+1)*C₁)*H^E*R^E := by ring
        _ ≤ C*H^E*R^E := by
          have : (2 : ℝ)^(a+1)*C₁ ≤ C := by
            have hh := mul_nonneg hcn hC₁.le
            unfold C
            nlinarith
          gcongr

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def LayerApproximation (t : ℝ) (θ : M.Index → ℝ) (j q : ℕ) (H : ℝ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ H ∧
    ∀ i, j < M.weight i → t^M.weight i*distanceToInteger ((q : ℝ)*θ i) ≤ H

def weightLayer (j : ℕ) : Finset M.Index :=
  letI := M.finiteIndex
  univ.filter (fun i => M.weight i = j)

theorem mem_weightLayer (j : ℕ) (i : M.Index) : i ∈ M.weightLayer j ↔ M.weight i = j := by
  simp [weightLayer]

private theorem scale_approximation_mul {t θ : ℝ} (ht : 0 ≤ t) (w q a : ℕ) :
    t^w*distanceToInteger (((q*a : ℕ) : ℝ)*θ) ≤
      (a : ℝ)*(t^w*distanceToInteger ((q : ℝ)*θ)) := by
  push_cast
  have he : (q : ℝ)*(a : ℝ)*θ = ((a : ℤ) : ℝ)*((q : ℝ)*θ) := by push_cast; ring
  rw [he]
  have h := distanceToInteger_int_mul_le (a : ℤ) ((q : ℝ)*θ)
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a)] at h
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg ht w)).trans_eq (by ring)

theorem extend_layerApproximation {t : ℝ} (ht : 0 ≤ t) {θ : M.Index → ℝ}
    {j q : ℕ} {H B : ℝ} (hB : 1 ≤ B) (h : M.LayerApproximation t θ (j+1) q H)
    (a : M.Index → ℕ) (ha : ∀ i, M.weight i = j+1 →
      1 ≤ a i ∧ (a i : ℝ) ≤ B ∧
        t^M.weight i*distanceToInteger ((a i : ℝ)*θ i) ≤ B) :
    M.LayerApproximation t θ j (q*∏ i ∈ M.weightLayer (j+1), a i)
      (H*B^(M.weightLayer (j+1)).card) := by
  classical
  let s := M.weightLayer (j+1)
  let p := ∏ i ∈ s, a i
  have hH : 1 ≤ H := (by exact_mod_cast h.1 : 1 ≤ (q : ℝ)).trans h.2.1
  have hp : (p : ℝ) ≤ B^s.card := by
    unfold p
    rw [Nat.cast_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi =>
      (ha i ((M.mem_weightLayer (j+1) i).mp hi)).2.1
  refine ⟨Nat.mul_pos h.1 (prod_pos fun i hi => (ha i ((M.mem_weightLayer (j+1) i).mp hi)).1),?_,?_⟩
  · change ((q*p : ℕ) : ℝ) ≤ H*B^s.card
    rw [Nat.cast_mul]
    exact mul_le_mul h.2.1 hp (Nat.cast_nonneg _) (zero_le_one.trans hH)
  · intro i hi
    by_cases he : M.weight i = j+1
    · have his : i ∈ s := (M.mem_weightLayer (j+1) i).mpr he
      let r := ∏ k ∈ s.erase i, a k
      have hp' : p = r*a i := (prod_erase_mul s a his).symm
      have hr : (r : ℝ) ≤ B^(s.erase i).card := by
        unfold r
        rw [Nat.cast_prod,← prod_const]
        exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k hk =>
          (ha k ((M.mem_weightLayer (j+1) k).mp (mem_of_mem_erase hk))).2.1
      have hc : (s.erase i).card+1 = s.card := card_erase_add_one his
      change t^M.weight i*distanceToInteger (((q*p : ℕ) : ℝ)*θ i) ≤ _
      rw [hp',← mul_assoc, mul_comm (q*r)]
      refine (scale_approximation_mul ht _ (a i) (q*r)).trans ?_
      have hiBound := (ha i he).2.2
      calc
        _ ≤ ((q*r : ℕ) : ℝ)*B := mul_le_mul_of_nonneg_left hiBound (Nat.cast_nonneg _)
        _ ≤ (H*B^(s.erase i).card)*B := by
          push_cast
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul h.2.1 hr (Nat.cast_nonneg _) (zero_le_one.trans hH)) (zero_le_one.trans hB)
        _ = _ := by rw [mul_assoc,← pow_succ, hc]
    · have hj : j+1 < M.weight i := by omega
      refine (scale_approximation_mul ht _ q p).trans ?_
      exact (mul_le_mul hp (h.2.2 i hj) (mul_nonneg (pow_nonneg ht _) (abs_nonneg _))
        (pow_nonneg (zero_le_one.trans hB) _)).trans_eq (mul_comm _ _)

theorem wordHeight_le_layerApproximation_zero {t : ℝ} (ht : 1 ≤ t) {θ : M.Index → ℝ}
    {q : ℕ} {H : ℝ} (h : M.LayerApproximation t θ 0 q H) :
    M.wordHeight t θ ≤ H := by
  refine (M.wordHeight_le_candidate ht θ h.1).trans ?_
  unfold heightCandidate
  exact max_le h.2.1 (sup'_le _ _ fun i _ => h.2.2 i (M.positive i))

def layerHeightConstant (C : ℝ) (e N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => let A := layerHeightConstant C e N k; A*(C*A^e)^N

def layerHeightExponent (e N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let a := layerHeightExponent e N k; a+e*(a+1)*N

theorem one_le_layerHeightConstant {C : ℝ} (hC : 1 ≤ C) (e N k : ℕ) :
    1 ≤ layerHeightConstant C e N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le ih
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ih)))

theorem descend_layerApproximations {t : ℝ} (ht : 1 ≤ t) (θ : M.Index → ℝ)
    {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (e N : ℕ)
    (hcard : ∀ j, (M.weightLayer j).card ≤ N)
    (hnew : ∀ j < d, ∀ q : ℕ, ∀ H : ℝ, M.LayerApproximation t θ (j+1) q H →
      ∀ i, M.weight i = j+1 → ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C*H^e*D^e ∧
        t^M.weight i*distanceToInteger ((a : ℝ)*θ i) ≤ C*H^e*D^e) :
    M.wordHeight t θ ≤ layerHeightConstant C e N d*D^(layerHeightExponent e N d) := by
  classical
  have hStep (k : ℕ) (hk : k ≤ d) :
      ∃ q, M.LayerApproximation t θ (d-k) q (layerHeightConstant C e N k*D^(layerHeightExponent e N k)) := by
    induction k with
    | zero =>
      exact ⟨1,le_rfl,by norm_num [layerHeightConstant,layerHeightExponent],
        fun i hi => False.elim ((M.bound i).not_gt hi)⟩
    | succ k ih =>
      let j := d-(k+1)
      have hj : j < d := by unfold j; omega
      let A := layerHeightConstant C e N k
      let a₀ := layerHeightExponent e N k
      let H := A*D^a₀
      let B := C*H^e*D^e
      have hA : 1 ≤ A := one_le_layerHeightConstant hC e N k
      have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)
      have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hH)) (one_le_pow₀ hD)
      obtain ⟨q,hq⟩ := ih (by omega)
      have hj' : d-k = j+1 := by unfold j; omega
      rw [hj'] at hq
      have hex (i : M.Index) : ∃ a : ℕ, M.weight i = j+1 →
          1 ≤ a ∧ (a : ℝ) ≤ B ∧ t^M.weight i*distanceToInteger ((a : ℝ)*θ i) ≤ B := by
        by_cases hi : M.weight i = j+1
        · obtain ⟨a,ha⟩ := hnew j hj q H hq i hi
          exact ⟨a,fun _ => ha⟩
        · exact ⟨1,fun h => False.elim (hi h)⟩
      choose a ha using hex
      have hh := M.extend_layerApproximation (zero_le_one.trans ht) hB hq a ha
      have hBound : H*B^(M.weightLayer (j+1)).card ≤
          layerHeightConstant C e N (k+1)*D^(layerHeightExponent e N (k+1)) := by
        have heB : B = (C*A^e)*D^(e*(a₀+1)) := by
          unfold B H
          rw [mul_pow,← pow_mul,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm a₀ e]
          ring
        calc
          _ ≤ H*B^N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hcard (j+1))) (zero_le_one.trans hH)
          _ = _ := by
            rw [heB,mul_pow,← pow_mul]
            change (A*D^a₀)*((C*A^e)^N*D^(e*(a₀+1)*N)) =
              (A*(C*A^e)^N)*D^(a₀+e*(a₀+1)*N)
            rw [pow_add]
            ring
      exact ⟨_,hh.1,hh.2.1.trans hBound,fun i hi => (hh.2.2 i hi).trans hBound⟩
  obtain ⟨q,hq⟩ := hStep d le_rfl
  rw [Nat.sub_self] at hq
  exact M.wordHeight_le_layerApproximation_zero ht hq

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

private theorem wordBox_eq_normalizedWordBox {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} {B t : ℝ} (ht : 0 < t)
    (hs : ∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) (θ : M.Index → ℝ) :
    ((t : ℂ)^n)⁻¹*∑ x ∈ integerWordBox n (B*t), w (fun k => (x k : ℝ)/t)*
      M.wordPhase θ (M.wordPoint letters x) = M.wordSum letters w t B θ := by
  unfold wordSum
  congr 1
  symm
  have hbox (x : Fin n → ℤ) : x ∈ wordBox n t B ↔ ∀ k, |(x k : ℝ)| ≤ B*t := by
    simp only [wordBox,Fintype.mem_piFinset,mem_Icc,← abs_le]
    exact forall_congr' fun k => by
      rw [Int.le_floor,Int.cast_abs]
  refine sum_subset (fun x hx => mem_integerWordBox.mpr fun k =>
    ((hbox x).mp hx k).trans (Int.le_ceil _)) ?_
  intro x _ hx
  rw [hbox] at hx
  push_neg at hx
  obtain ⟨k,hk⟩ := hx
  rw [hs _ ⟨k,by rwa [abs_div,abs_of_pos ht,lt_div_iff₀ ht]⟩,zero_mul]

open scoped Classical in
theorem heightFromLargeSum :
    ∃ L : ℕ, 0 < L ∧ ∃ E : ℕ,
    ∀ {K n : ℕ}, 0 < K → ∀ (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → L*K ≤ alts.length →
      ∀ {W B : ℝ}, 1 ≤ W → 0 ≤ B →
      ∃ C ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound (d*K) w W →
      (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
      ∀ {t δ : ℝ}, 1 ≤ t → 0 < δ → δ ≤ 1 → ∀ θ : M.Index → ℝ,
        δ ≤ ‖M.wordSum letters w t B θ‖ →
        M.wordHeight t θ ≤ C*δ^(-((E : ℝ)/(K : ℝ))) := by
  classical
  letI := M.finiteIndex
  obtain ⟨L,hL,hEmbed⟩ := M.embedBracket
  choose E hE hEprod using fun j => M.individualDenom j
  let e := (range d).sup E
  let N := Fintype.card M.Index
  refine ⟨L,hL,layerHeightExponent e N d,?_⟩
  intro K n hK letters alts hnodup hsub hchain hlength W B hW hB
  let lo (i : M.Index) := univ.filter (fun k => M.weight k ≤ M.weight i)
  let hi (i : M.Index) := univ.filter (fun k => M.weight i < M.weight k)
  have hsplit (i : M.Index) (θ : M.Index → ℝ) (x : Fin n → ℤ) :
      phase (M.lowWordPhase letters (lo i) θ x+M.lowWordPhase letters (hi i) θ x) =
        M.wordPhase θ (M.wordPoint letters x) := by
    unfold wordPhase lowWordPhase lo hi
    congr 1
    simpa only [not_le] using
      sum_filter_add_sum_filter_not (univ : Finset M.Index) (fun k => M.weight k ≤ M.weight i)
        (fun k => θ k*((M.wordPoint letters x).coord k : ℝ))
  have hChoices (i : M.Index) :
      ∃ C ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound (d*K) w W →
        (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
        ∀ {t δ H : ℝ} {q : ℕ}, 1 ≤ t → 0 < δ → δ ≤ 1 → ∀ θ : M.Index → ℝ,
        M.LayerApproximation t θ (M.weight i) q H → δ ≤ ‖M.wordSum letters w t B θ‖ →
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C*H^e*(wordDecayBase K δ)^e ∧
          t^M.weight i*distanceToInteger ((m : ℝ)*θ i) ≤ C*H^e*(wordDecayBase K δ)^e := by
    let j := M.weight i-1
    have hj : M.weight i = j+1 := by
      have hp := M.positive i
      dsimp [j]
      omega
    have hjd : j < d := by
      have hb := M.bound i
      omega
    have hej : E j ≤ e := le_sup (mem_range.mpr hjd)
    obtain ⟨tree,c,D,hTree,hc,hD⟩ := hEmbed K n letters i alts hnodup hsub hchain hlength
    rw [hj] at hTree
    generalize hLeaves : tree.leaves = j' at D hD hTree
    clear hLeaves
    subst j'
    obtain ⟨C,hC,hDen⟩ := hEprod j hK letters (lo i) (hi i) i
      (by simp [lo]) hj (fun k hk => (mem_filter.mp hk).2.trans_eq hj)
      c hc D (fun r k hk => hD r k (mem_filter.mp hk).2) hW hB
    refine ⟨C,hC,?_⟩
    intro w hw hs t δ H q ht hδ hδ₁ θ hA hLarge
    have hH : 1 ≤ H := (by exact_mod_cast hA.1 : (1 : ℝ) ≤ q).trans hA.2.1
    have hR : 1 ≤ wordDecayBase K δ := one_le_wordDecayBase K hδ hδ₁
    haveI : NeZero q := ⟨Nat.ne_of_gt hA.1⟩
    obtain ⟨m,hm,hm',hmErr⟩ := hDen (hw.mono_order (Nat.mul_le_mul_right K (Nat.succ_le_of_lt hjd)))
      hs ht hH hA.2.1 hδ hδ₁ θ
      (fun k hk => hA.2.2 k (mem_filter.mp hk).2)
      (by simpa only [hsplit i θ, M.wordBox_eq_normalizedWordBox letters (zero_lt_one.trans_le ht) hs θ] using hLarge)
    have hmc : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    have hmon : C*H^(E j)*(wordDecayBase K δ)^(E j) ≤ C*H^e*(wordDecayBase K δ)^e := by
      gcongr
    refine ⟨m.toNat,by omega,?_,?_⟩
    · exact hmc.le.trans (hm'.trans hmon)
    · rw [hmc]
      exact hmErr.trans hmon
  choose C hC hChoice using hChoices
  let A := 1+∑ i : M.Index, C i
  have hA : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg fun i _ => zero_le_one.trans (hC i))
  have hCA (i : M.Index) : C i ≤ A :=
    (single_le_sum (fun k _ => zero_le_one.trans (hC k)) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨layerHeightConstant A e N d,one_le_layerHeightConstant hA e N d,?_⟩
  intro w hw hs t δ ht hδ hδ₁ θ hLarge
  rw [← wordDecayBase_pow K _ hδ.le]
  apply M.descend_layerApproximations ht θ hA (one_le_wordDecayBase K hδ hδ₁) e N
    (fun j => card_le_univ (M.weightLayer j))
  intro j _ q H hLayer i hWi
  obtain ⟨m,hm,hSize,hErr⟩ := hChoice i hw hs ht hδ hδ₁ θ (hWi.symm ▸ hLayer) hLarge
  have hH : 0 ≤ H := (Nat.cast_nonneg q).trans hLayer.2.1
  have hmon : C i*H^e*(wordDecayBase K δ)^e ≤ A*H^e*(wordDecayBase K δ)^e := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCA i) (pow_nonneg hH _))
      (pow_nonneg (zero_le_one.trans (one_le_wordDecayBase K hδ hδ₁)) _)
  exact ⟨m,hm,hSize.trans hmon,hErr.trans hmon⟩

end NilpotentActions.GradedModel
end

noncomputable section
open scoped ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

theorem wordDecay_uniform {A : ℝ} (hA : 0 < A) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ,
    ∀ {n : ℕ} (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {W B : ℝ}, 1 ≤ W → 0 ≤ B →
      ∃ C ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w W →
      (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
      ∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → ℝ,
        ‖M.wordSum letters w t B θ‖ ≤ C*(M.wordHeight t θ)^(-A) := by
  obtain ⟨L,hL,E,hHeight⟩ := M.heightFromLargeSum
  let K := ⌈A*E⌉₊+1
  have hK : 0 < K := by unfold K; omega
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hAE : A*(E : ℝ) ≤ K :=
    (Nat.le_ceil _).trans (by unfold K; push_cast; linarith)
  refine ⟨L*K,Nat.mul_pos hL hK,d*K,?_⟩
  intro n letters alts hnodup hsub hchain hlen W B hW hB
  obtain ⟨C,hC,hBound⟩ := hHeight hK letters alts hnodup hsub hchain hlen hW hB
  let D := max 1 (W*(2*B+1)^n)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D*C^A,one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hC hA.le),?_⟩
  intro w hw hs t ht θ
  let h := M.wordHeight t θ
  have hh : 0 < h := zero_lt_one.trans_le (M.one_le_wordHeight t θ)
  let S := ‖M.wordSum letters w t B θ‖
  have hS : 0 ≤ S := norm_nonneg _
  by_cases hz : S = 0
  · change S ≤ _
    rw [hz]
    positivity
  let δ := min 1 S
  have hδ : 0 < δ := lt_min zero_lt_one (lt_of_le_of_ne hS (Ne.symm hz))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδS : δ ≤ S := min_le_right _ _
  have htriv : S ≤ D :=
    (M.norm_wordSum_le letters (zero_le_one.trans hW) hw.norm_le ht hB θ).trans
      (le_max_right _ _)
  have hSδ : S ≤ D*δ := by
    by_cases hle : S ≤ 1
    · dsimp only [δ]
      rw [min_eq_right hle]
      exact le_mul_of_one_le_left hS hD
    · dsimp only [δ]
      rw [min_eq_left (le_of_not_ge hle),mul_one]
      exact htriv
  have hheight : h ≤ C*δ^(-((E : ℝ)/(K : ℝ))) := hBound hw hs ht hδ hδ₁ θ hδS
  have hδA : δ*(δ^(-((E : ℝ)/(K : ℝ))))^A ≤ 1 := by
    nth_rw 1 [← Real.rpow_one δ]
    rw [← Real.rpow_mul hδ.le,← Real.rpow_add hδ]
    apply Real.rpow_le_one hδ.le hδ₁
    have h : (E : ℝ)/(K : ℝ)*A ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one hKr,mul_comm]
      exact hAE
    linarith
  have hδh : δ*h^A ≤ C^A := by
    calc
      _ ≤ δ*(C*δ^(-((E : ℝ)/(K : ℝ))))^A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hheight hA.le) hδ.le
      _ = C^A*(δ*(δ^(-((E : ℝ)/(K : ℝ))))^A) := by
        rw [Real.mul_rpow (zero_le_one.trans hC) (Real.rpow_nonneg hδ.le _)]
        ring
      _ ≤ C^A := mul_le_of_le_one_right (by positivity) hδA
  change S ≤ D*C^A*h^(-A)
  rw [Real.rpow_neg hh.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hh _)]
  calc
    _ ≤ (D*δ)*h^A := mul_le_mul_of_nonneg_right hSδ (Real.rpow_nonneg hh.le _)
    _ = D*(δ*h^A) := mul_assoc _ _ _
    _ ≤ D*C^A := mul_le_mul_of_nonneg_left hδh (zero_le_one.trans hD)

theorem wordDecay {A : ℝ} (hA : 0 < A) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
    ∀ {n : ℕ} (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {w : (Fin n → ℝ) → ℂ}, ContDiff ℝ ∞ w → ∀ {B : ℝ}, 0 ≤ B →
      (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
      ∃ C ≥ 1, ∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → ℝ,
        ‖M.wordSum letters w t B θ‖ ≤ C*(M.wordHeight t θ)^(-A) := by
  obtain ⟨s₀,hs₀,m,h⟩ := M.wordDecay_uniform hA
  refine ⟨s₀,hs₀,?_⟩
  intro n letters alts hn hl hc hlen w hw B hB hs
  obtain ⟨W,hW,hw'⟩ := exists_wordDerivativeBound m hw hs
  obtain ⟨C,hC,hbound⟩ := h letters alts hn hl hc hlen hW hB
  exact ⟨C,hC,hbound hw' hs⟩

end NilpotentActions.GradedModel
end
