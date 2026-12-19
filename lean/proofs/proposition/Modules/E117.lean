import Mathlib

/- A nontrivial analytic function has a null zero set. Restrict to lines through a nonzero point and swap the two variables. -/

open MeasureTheory Filter
namespace E117

theorem zero_null {f : (Fin 10 → ℝ) → ℝ} {a : Fin 10 → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (ha : f a ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  let p := fun (x : Fin 10 → ℝ) (r : ℝ) => f (r • x + a) ≠ 0
  have hp : ∀ᵐ x ∂volume, ∀ᵐ r ∂volume, p x r := by
    apply Eventually.of_forall
    intro x
    have hl : AnalyticOnNhd ℝ (fun r : ℝ => f (r • x + a)) Set.univ := by
      intro r _
      exact (hf _ (Set.mem_univ _)).comp (f := fun r : ℝ => r • x + a) (x := r)
        ((analyticAt_id.smul analyticAt_const).add analyticAt_const)
    have h0 := hl.preimage_zero_mem_codiscreteWithin (x := 0) (by simpa using ha) (Set.mem_univ _) isConnected_univ
    have hl' : ae (volume : Measure ℝ) ≤ codiscreteWithin (Set.univ : Set ℝ) := by
      simpa using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ))
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)))
    exact hl' h0
  have hc : Continuous f := continuousOn_univ.mp hf.continuousOn
  have hm : MeasurableSet {z : (Fin 10 → ℝ) × ℝ | p z.1 z.2} := by
    exact (isOpen_ne_fun (hc.comp ((continuous_snd.smul continuous_fst).add
      (continuous_const (y := a)))) continuous_const).measurableSet
  have hr := (Measure.ae_ae_comm (p := p) hm).mp hp
  obtain ⟨r, h, hn⟩ := (hr.and (show ∀ᵐ r : ℝ ∂volume, r ≠ 0 from
    (ae_iff.mpr (by simp)))).exists
  have ht := (measurePreserving_add_right (volume : Measure (Fin 10 → ℝ)) (-a)).quasiMeasurePreserving
  have hs := (volume : Measure (Fin 10 → ℝ)).quasiMeasurePreserving_smul (inv_ne_zero hn)
  filter_upwards [(hs.comp ht).ae h] with x hx
  simpa [p, Function.comp_def, smul_inv_smul₀ hn] using hx

end E117

/- Project the derivative through a left inverse at one point. Its determinant detects loss of rank. -/
open MeasureTheory
namespace E117

abbrev Angles := Fin 10 → ℝ

theorem analytic_det (A : Angles → Matrix (Fin 10) (Fin 10) ℝ)
    (x : Angles) (h : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact h _ _

theorem rank_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {f : Angles → E} (hf : AnalyticOnNhd ℝ f Set.univ)
    {a : Angles} (ha : Function.Injective (fderiv ℝ f a)) :
    (volume : Measure Angles)
      {x | Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≠ 10} = 0 := by
  obtain ⟨g, hg⟩ := (fderiv ℝ f a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let A := fun x => LinearMap.toMatrix' (g.comp (fderiv ℝ f x).toLinearMap)
  have hd : AnalyticOnNhd ℝ (fun x => (A x).det) Set.univ := by
    intro x _
    apply analytic_det A
    intro i j
    let ev := ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ) : Angles)
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) i
    simp only [A, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    exact (pr.analyticAt _).comp ((g.toContinuousLinearMap.analyticAt _).comp
      ((ev.analyticAt _).comp (hf x (Set.mem_univ x)).fderiv))
  have hn : (A a).det ≠ 0 := by
    simp [A, hg]
  have hall : ∀ᵐ x ∂(volume : Measure Angles),
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = 10 := by
    filter_upwards [zero_null hd hn] with x hx
    have hu := (Matrix.isUnit_iff_isUnit_det (A x)).mpr (isUnit_iff_ne_zero.mpr hx)
    have hi : Function.Injective (fderiv ℝ f x).toLinearMap := by
      intro y z h
      apply Matrix.mulVec_injective_of_isUnit hu
      simp only [A, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, h]
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Angles]
  exact ae_iff.mp hall

end E117

/- Unitary symplectic rotations and their conjugation actions. -/
open Matrix
namespace E117
noncomputable section
abbrev B := Fin 2 → Fin 2
abbrev M := Matrix B B ℂ

def rot (a : M) (t : ℝ) : M :=
  Real.cos (t/2) • (1 : M) + Real.sin (t/2) • a
def symp (J u : M) := uᴴ * u = 1 ∧ u * J * uᵀ = J
def skew (J a : M) := aᴴ = -a ∧ a * a = -1 ∧ a * J = -(J * aᵀ)

theorem symp.mul {J u v : M} (hu : symp J u) (hv : symp J v) : symp J (u*v) := by
  constructor
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc uᴴ, hu.1, one_mul, hv.1]
  · rw [transpose_mul, mul_assoc, mul_assoc, ← mul_assoc J, ← mul_assoc v, ← mul_assoc v J, hv.2, ← mul_assoc, hu.2]

theorem rotStar {J a : M} (h : skew J a) (t : ℝ) :
    (rot a t)ᴴ = Real.cos (t/2) • (1 : M) - Real.sin (t/2) • a := by
  simp [rot, h.1, sub_eq_add_neg]

theorem rotInv {J a : M} (h : skew J a) (t : ℝ) :
    (rot a t)ᴴ * rot a t = 1 := by
  rw [rotStar h]
  unfold rot
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, smul_smul, h.2.1, smul_neg]
  rw [mul_comm (Real.sin _) (Real.cos _)]
  all_goals
    have e : (Real.cos (t/2) * Real.cos (t/2)) • (1 : M) +
        (Real.sin (t/2) * Real.sin (t/2)) • (1 : M) = 1 := by
      rw [← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    conv_rhs => rw [← e]
    abel

theorem rotSymp {J a : M} (h : skew J a) (t : ℝ) : symp J (rot a t) := by
  have hu := rotInv h t
  have hJ : rot a t * J = J * (rot a t)ᴴᵀ := by
    rw [rotStar h]
    simp [rot, add_mul, mul_add, h.2.2, sub_eq_add_neg]
  refine ⟨hu, ?_⟩
  rw [hJ, mul_assoc, ← transpose_mul, mul_eq_one_comm.mp hu, transpose_one, mul_one]

def act (u x : M) := u * x * uᴴ

theorem act_add (u x y : M) : act u (x+y) = act u x + act u y := by
  simp [act, mul_add, add_mul]

theorem act_smul (u : M) (r : ℝ) (x : M) : act u (r • x) = r • act u x := by
  simp [act]

theorem act_mul (u v x : M) : act (u*v) x = act u (act v x) := by
  simp [act, mul_assoc]

theorem act_fixed {J a x : M} (h : skew J a) (hx : a*x = x*a) (t : ℝ) :
    act (rot a t) x = x := by
  have h1 : rot a t * x = x * rot a t := by simp [rot, add_mul, mul_add, hx]
  rw [act, h1, mul_assoc, mul_eq_one_comm.mp (rotInv h t), mul_one]

theorem act_turn {J a x y : M} (h : skew J a) (hx : a*x = y)
    (hy : x*a = -y) (t : ℝ) :
    act (rot a t) x = Real.cos t • x + Real.sin t • y := by
  have he : y*a = x := by rw [← neg_neg y, ← hy, neg_mul, mul_assoc, h.2.1]; simp
  have ht : Real.cos t = Real.cos (t/2) * Real.cos (t/2) - Real.sin (t/2) * Real.sin (t/2) := by
    simpa only [show t/2 + t/2 = t by ring] using Real.cos_add (t/2) (t/2)
  have hs : Real.sin t = Real.sin (t/2) * Real.cos (t/2) + Real.cos (t/2) * Real.sin (t/2) := by
    simpa only [show t/2 + t/2 = t by ring] using Real.sin_add (t/2) (t/2)
  rw [act, rotStar h, ht, hs]
  unfold rot
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hx,
    hy, he, smul_add, smul_smul, smul_neg, sub_smul, add_smul]
  abel
end
end E117

/- Differentiate along the line x + t v, translating the tangent by the inverse on the right. -/
open Matrix
open scoped Matrix.Norms.Operator
namespace E117
noncomputable section

def gate (a : M) (j : Fin 10) (x : Angles) := rot a (x j)

theorem gateAnalytic (a : M) (j : Fin 10) (x : Angles) :
    AnalyticAt ℝ (gate a j) x := by
  have hh : AnalyticAt ℝ (fun y : Angles => y j / 2) x := by
    simp only [div_eq_mul_inv]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) j).analyticAt x).fun_mul
      analyticAt_const
  exact (((Real.analyticAt_cos).comp hh).fun_smul analyticAt_const).fun_add
    (((Real.analyticAt_sin).comp hh).fun_smul analyticAt_const)

theorem rotDeriv {a J : M} (ha : skew J a) (x : ℝ) :
    HasDerivAt (rot a) ((1/2 : ℝ) • (a * rot a x)) x := by
  have ht := (hasDerivAt_id' x).div_const (2:ℝ)
  have he := (ht.cos.smul_const (1:M)).add (ht.sin.smul_const a)
  convert he using 1 <;> try rfl
  simp only [rot, mul_add, mul_smul_comm, mul_one, ha.2.1, smul_neg, smul_add, smul_smul]
  module

def moving (f : Angles → M) (x v : Angles) (r : ℝ) := f (x + r • v)

structure Tangent (f : Angles → M) (x v : Angles) (d : M) : Prop where
  unit : (f x)ᴴ * f x = 1
  rate : HasDerivAt (moving f x v) (d * f x) 0

theorem gateTangent {a J : M} (ha : skew J a) (j : Fin 10) (x v : Angles) :
    Tangent (gate a j) x v ((v j / 2) • a) := by
  refine ⟨rotInv ha _, ?_⟩
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (x j)
  have he := (rotDeriv ha (x j + 0 * v j)).scomp (0 : ℝ) ht
  simp only [zero_mul, add_zero, one_mul, smul_smul] at he
  rw [smul_mul_assoc, div_eq_mul_one_div]
  exact he

theorem Tangent.mul {f g : Angles → M} {x v : Angles} {d e : M}
    (hf : Tangent f x v d) (hg : Tangent g x v e) :
    Tangent (fun z => f z * g z) x v (d + act (f x) e) := by
  constructor
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc (f x)ᴴ, hf.unit, one_mul, hg.unit]
  · have he := hf.rate.mul hg.rate
    have e1 : moving f x v 0 = f x := by simp [moving]
    have e2 : moving g x v 0 = g x := by simp [moving]
    rw [e1, e2] at he
    rw [add_mul, act, mul_assoc (f x * e), ← mul_assoc (f x)ᴴ, hf.unit, one_mul,
      ← mul_assoc d, mul_assoc (f x)]
    exact he

def entries : M →ₗ[ℝ] (B → B → ℂ) where
  toFun m i j := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zeroTangent {f : Angles → M} {x v : Angles} {d : M}
    (hf : Tangent f x v d) (han : AnalyticAt ℝ f x)
    (hz : fderiv ℝ (fun y => entries (f y)) x v = 0) : d = 0 := by
  let g := entries.toContinuousLinearMap
  have h₁ := (g.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf.rate)
  have hv : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h₂ := (((g.analyticAt _).comp han).differentiableAt.hasFDerivAt)
  have h₃ := h₂.comp_hasDerivAt_of_eq (0 : ℝ) hv (by simp)
  have he : entries (d * f x) = 0 := (h₁.unique h₃).trans hz
  have hm : d * f x = 0 := by ext i j; exact congrFun (congrFun he i) j
  calc
    d = d * (f x * (f x)ᴴ) := by rw [mul_eq_one_comm.mp hf.unit, mul_one]
    _ = 0 := by rw [← mul_assoc, hm, zero_mul]

end
end E117

/- The ten independent angles act on four generators in the order 1213141231. -/
open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace E117
noncomputable section

def circ (a b c d : M) (x : Angles) : M :=
  gate a 0 x *
    gate b 1 x *
    gate a 2 x *
    gate c 3 x *
    gate a 4 x *
    gate d 5 x *
    gate a 6 x *
    gate b 7 x *
    gate c 8 x *
    gate a 9 x

def combo (a b c d : M) (x v : Angles) : M :=
    ((v 0 / 2) • a) +
    act (gate a 0 x) ((v 1 / 2) • b) +
    act (gate a 0 x * gate b 1 x) ((v 2 / 2) • a) +
    act (gate a 0 x * gate b 1 x * gate a 2 x) ((v 3 / 2) • c) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x) ((v 4 / 2) • a) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x * gate a 4 x) ((v 5 / 2) • d) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x * gate a 4 x * gate d 5 x) ((v 6 / 2) • a) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x * gate a 4 x * gate d 5 x * gate a 6 x) ((v 7 / 2) • b) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x * gate a 4 x * gate d 5 x * gate a 6 x * gate b 7 x) ((v 8 / 2) • c) +
    act (gate a 0 x * gate b 1 x * gate a 2 x * gate c 3 x * gate a 4 x * gate d 5 x * gate a 6 x * gate b 7 x * gate c 8 x) ((v 9 / 2) • a)

variable {J a b c d : M}
theorem circSymp (ha : skew J a) (hb : skew J b) (hc : skew J c) (hd : skew J d)
    (x : Angles) : symp J (circ a b c d x) :=
  ((((((((((rotSymp ha (x 0)).mul (rotSymp hb (x 1))).mul (rotSymp ha (x 2))).mul (rotSymp hc (x 3))).mul (rotSymp ha (x 4))).mul (rotSymp hd (x 5))).mul (rotSymp ha (x 6))).mul (rotSymp hb (x 7))).mul (rotSymp hc (x 8))).mul (rotSymp ha (x 9)))

theorem circRate (ha : skew J a) (hb : skew J b) (hc : skew J c) (hd : skew J d)
    (x v : Angles) : Tangent (circ a b c d) x v (combo a b c d x v) :=
  ((((((((((gateTangent ha 0 x v).mul (gateTangent hb 1 x v)).mul (gateTangent ha 2 x v)).mul (gateTangent hc 3 x v)).mul (gateTangent ha 4 x v)).mul (gateTangent hd 5 x v)).mul (gateTangent ha 6 x v)).mul (gateTangent hb 7 x v)).mul (gateTangent hc 8 x v)).mul (gateTangent ha 9 x v))

theorem circAn (a b c d : M) (y : Angles) : AnalyticAt ℝ (circ a b c d) y :=
  ((((((((((gateAnalytic a 0 y).fun_mul (gateAnalytic b 1 y)).fun_mul (gateAnalytic a 2 y)).fun_mul (gateAnalytic c 3 y)).fun_mul (gateAnalytic a 4 y)).fun_mul (gateAnalytic d 5 y)).fun_mul (gateAnalytic a 6 y)).fun_mul (gateAnalytic b 7 y)).fun_mul (gateAnalytic c 8 y)).fun_mul (gateAnalytic a 9 y))

theorem circRank (ha : skew J a) (hb : skew J b) (hc : skew J c) (hd : skew J d)
    (x : Angles) (hi : ∀ v, combo a b c d x v = 0 → v = 0) :
    (volume : Measure Angles)
      {y | Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun t => entries (circ a b c d t)) y).toLinearMap) ≠ 10} = 0 := by
  apply rank_ae (a := x)
  · intro z _
    exact (entries.toContinuousLinearMap.analyticAt _).comp (circAn a b c d z)
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact hi v (zeroTangent (circRate ha hb hc hd x v) (circAn a b c d x) hv)

end
end E117

/- Represent a monomial matrix by one column and one phase per row. -/
open Matrix
namespace E117
noncomputable section

def mk (x y : Fin 2) : B := fun i => if i = 0 then x else y

theorem bit_cases (p : B → Prop) (h : ∀ x y, p (mk x y)) (z : B) : p z := by
  have he : mk (z 0) (z 1) = z := by funext i; fin_cases i <;> rfl
  exact he ▸ h (z 0) (z 1)

def ph (n : Fin 4) : ℂ := match n.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

theorem ph_add (i j : Fin 4) : ph (i+j) = ph i * ph j := by
  fin_cases i <;> fin_cases j <;> norm_num [ph, Fin.add_def, Complex.I_mul_I]

structure Code where
  pos : B → B
  amp : B → Fin 4

def mon (z : Code) : M := fun i j => if z.pos i = j then ph (z.amp i) else 0
def prodC (z w : Code) : Code := ⟨fun i => w.pos (z.pos i), fun i => z.amp i + w.amp (z.pos i)⟩
def shift (k : Fin 4) (z : Code) : Code := ⟨z.pos, fun i => k + z.amp i⟩
def idC : Code := ⟨id, fun _ => 0⟩

theorem mon_mul (z w : Code) : mon z * mon w = mon (prodC z w) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.pos i)]
  · simp [mon, prodC, ph_add, mul_ite]
  · intro k _ h; simp [mon, Ne.symm h]
  · simp

theorem mon_neg (z : Code) : -mon z = mon (shift 2 z) := by
  ext i j
  simp [mon, shift, ph_add, show ph 2 = -1 from rfl, neg_ite]

theorem mon_scale (k : Fin 4) (z : Code) : ph k • mon z = mon (shift k z) := by
  ext i j
  simp [mon, shift, ph_add, mul_ite]

theorem mon_id : (1 : M) = mon idC := by
  ext i j
  simp [mon, idC, Matrix.one_apply, show ph 0 = 1 from rfl]

theorem mon_eq {z w : Code}
    (h : ∀ x y : Fin 2, (z.pos (mk x y) 0, z.pos (mk x y) 1, z.amp (mk x y)) =
                           (w.pos (mk x y) 0, w.pos (mk x y) 1, w.amp (mk x y))) :
    mon z = mon w := by
  ext i j
  revert i
  refine bit_cases _ ?_
  intro x y
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj (h x y) |>.imp_right Prod.mk.inj
  have h' : z.pos (mk x y) = w.pos (mk x y) := by funext i; fin_cases i <;> assumption
  simp only [mon,h',h₃]

def bitX (x : Fin 2) := x + 1
def ca : Code := ⟨fun i => mk (bitX (i 0)) (i 1), fun _ => 3⟩
def cb : Code := ⟨fun i => mk (bitX (i 0)) (i 1), fun i => if i 0 = 0 then 2 else 0⟩
def cc : Code := ⟨fun i => mk (i 0) (bitX (i 1)), fun i => if i 0 = 0 then 3 else 1⟩
def cd : Code := ⟨id, fun i => if i 0 = i 1 then 3 else 1⟩
def cj : Code := shift 2 cb

end
end E117

/- The four skew generators and five Hermitian frame elements. Each generator rotates exactly two elements. -/
open Matrix
namespace E117
noncomputable section

def flipC (c : Code) : Code := ⟨c.pos, fun i => c.amp (c.pos i)⟩
def starC (c : Code) : Code := ⟨c.pos, fun i => -c.amp (c.pos i)⟩

def invPos (c : Code) : Prop :=
  ∀ x y : Fin 2, (c.pos (c.pos (mk x y)) 0, c.pos (c.pos (mk x y)) 1) = (x,y)

theorem pos_inv {c : Code} (h : invPos c) : Function.Involutive c.pos := by
  refine bit_cases (fun i => c.pos (c.pos i) = i) ?_
  intro x y
  have hh := Prod.mk.inj (h x y)
  funext i
  fin_cases i
  · exact hh.1
  · exact hh.2

theorem monT {c : Code} (h : invPos c) : (mon c)ᵀ = mon (flipC c) := by
  ext i j
  simp only [transpose_apply, mon, flipC]
  have hi := pos_inv h
  by_cases he : c.pos i = j
  · subst j; simp [hi i]
  · have hne : c.pos j ≠ i := fun h' => he (by rw [← h', hi j])
    simp [he, hne]

theorem phStar (i : Fin 4) : star (ph i) = ph (-i) := by
  fin_cases i <;> norm_num [ph, Fin.neg_def]

theorem monH {c : Code} (h : invPos c) : (mon c)ᴴ = mon (starC c) := by
  ext i j
  simp only [conjTranspose_apply, mon, starC]
  have hi := pos_inv h
  by_cases he : c.pos i = j
  · subst j; simp [hi i, phStar]
  · have hne : c.pos j ≠ i := fun h' => he (by rw [← h', hi j])
    simp [he, hne]

def g0 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 1 else mk 0 0) else (if i 1 = 0 then mk 1 1 else mk 1 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 3 else 1) else (if i 1 = 0 then 1 else 3))⟩
def g1 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 1 else mk 1 0) else (if i 1 = 0 then mk 0 1 else mk 0 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 2) else (if i 1 = 0 then 2 else 0))⟩
def g2 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 1 else mk 1 0) else (if i 1 = 0 then mk 0 1 else mk 0 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 3 else 1) else (if i 1 = 0 then 3 else 1))⟩
def g3 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 0 else mk 0 1) else (if i 1 = 0 then mk 1 0 else mk 1 1)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 2) else (if i 1 = 0 then 0 else 2))⟩
def g4 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 1 else mk 0 0) else (if i 1 = 0 then mk 1 1 else mk 1 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 2 else 2) else (if i 1 = 0 then 2 else 2))⟩

theorem invA : invPos ca := by unfold invPos; decide

theorem skewA : skew (mon cj) (mon ca) := by
  unfold skew
  rw [monH invA, monT invA]
  simp only [mon_mul, mon_neg, mon_id]
  refine ⟨?_, ?_, ?_⟩ <;> apply mon_eq <;> decide

theorem turnA0 (t : ℝ) : act (rot (mon ca) t) (mon g0) =
    Real.cos t • (mon g0) + Real.sin t • mon g1 := by
  apply act_turn skewA
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnA1 (t : ℝ) : act (rot (mon ca) t) (mon g1) =
    Real.cos t • (mon g1) + Real.sin t • (-mon g0) := by
  apply act_turn skewA
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnA2 (t : ℝ) : act (rot (mon ca) t) (mon g2) =
    (mon g2) := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnA3 (t : ℝ) : act (rot (mon ca) t) (mon g3) =
    (mon g3) := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnA4 (t : ℝ) : act (rot (mon ca) t) (mon g4) =
    (mon g4) := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem invB : invPos cb := by unfold invPos; decide

theorem skewB : skew (mon cj) (mon cb) := by
  unfold skew
  rw [monH invB, monT invB]
  simp only [mon_mul, mon_neg, mon_id]
  refine ⟨?_, ?_, ?_⟩ <;> apply mon_eq <;> decide

theorem turnB0 (t : ℝ) : act (rot (mon cb) t) (mon g0) =
    Real.cos t • (mon g0) + Real.sin t • mon g2 := by
  apply act_turn skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnB1 (t : ℝ) : act (rot (mon cb) t) (mon g1) =
    (mon g1) := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnB2 (t : ℝ) : act (rot (mon cb) t) (mon g2) =
    Real.cos t • (mon g2) + Real.sin t • (-mon g0) := by
  apply act_turn skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnB3 (t : ℝ) : act (rot (mon cb) t) (mon g3) =
    (mon g3) := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnB4 (t : ℝ) : act (rot (mon cb) t) (mon g4) =
    (mon g4) := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem invC : invPos cc := by unfold invPos; decide

theorem skewC : skew (mon cj) (mon cc) := by
  unfold skew
  rw [monH invC, monT invC]
  simp only [mon_mul, mon_neg, mon_id]
  refine ⟨?_, ?_, ?_⟩ <;> apply mon_eq <;> decide

theorem turnC0 (t : ℝ) : act (rot (mon cc) t) (mon g0) =
    Real.cos t • (mon g0) + Real.sin t • mon g3 := by
  apply act_turn skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnC1 (t : ℝ) : act (rot (mon cc) t) (mon g1) =
    (mon g1) := by
  apply act_fixed skewC
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnC2 (t : ℝ) : act (rot (mon cc) t) (mon g2) =
    (mon g2) := by
  apply act_fixed skewC
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnC3 (t : ℝ) : act (rot (mon cc) t) (mon g3) =
    Real.cos t • (mon g3) + Real.sin t • (-mon g0) := by
  apply act_turn skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnC4 (t : ℝ) : act (rot (mon cc) t) (mon g4) =
    (mon g4) := by
  apply act_fixed skewC
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem invD : invPos cd := by unfold invPos; decide

theorem skewD : skew (mon cj) (mon cd) := by
  unfold skew
  rw [monH invD, monT invD]
  simp only [mon_mul, mon_neg, mon_id]
  refine ⟨?_, ?_, ?_⟩ <;> apply mon_eq <;> decide

theorem turnD0 (t : ℝ) : act (rot (mon cd) t) (mon g0) =
    Real.cos t • (mon g0) + Real.sin t • mon g4 := by
  apply act_turn skewD
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem turnD1 (t : ℝ) : act (rot (mon cd) t) (mon g1) =
    (mon g1) := by
  apply act_fixed skewD
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnD2 (t : ℝ) : act (rot (mon cd) t) (mon g2) =
    (mon g2) := by
  apply act_fixed skewD
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnD3 (t : ℝ) : act (rot (mon cd) t) (mon g3) =
    (mon g3) := by
  apply act_fixed skewD
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem turnD4 (t : ℝ) : act (rot (mon cd) t) (mon g4) =
    Real.cos t • (mon g4) + Real.sin t • (-mon g0) := by
  apply act_turn skewD
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

end
end E117

/- Two observed coordinates cannot attain the requested values simultaneously. -/

namespace E117
abbrev T := Fin 10 → ℝ

noncomputable def pairTurn (t : ℝ) (x y : ℝ) : ℝ × ℝ :=
  (Real.cos t * x + Real.sin t * y, Real.cos t * y - Real.sin t * x)

noncomputable def outputs (t : T) (a b c d e : ℝ) : ℝ × ℝ :=
  let p := pairTurn (t 0) a b
  let q := pairTurn (t 1) p.1 c
  let r := pairTurn (t 2) q.1 p.2
  let u := pairTurn (t 3) r.1 d
  let v := pairTurn (t 4) u.1 r.2
  let w := pairTurn (t 5) v.1 e
  let x := pairTurn (t 6) w.1 v.2
  let y := pairTurn (t 7) x.1 q.2
  let z := pairTurn (t 8) y.1 u.2
  (y.2, z.2)

theorem missed (t : T)
    (h3 : (outputs t 0 0 0 1 0).1 = -1)
    (h4 : outputs t 0 0 0 0 1 = (0, -1)) : False := by
  have hs : Real.sin (t 7) ≠ 0 := by
    intro he
    simp [outputs, pairTurn, he] at h3
  have h₁ := congrArg Prod.fst h4
  have h₂ := congrArg Prod.snd h4
  simp only [outputs, pairTurn, mul_zero, sub_zero, add_zero, zero_add] at h₁ h₂
  have h : Real.cos (t 6) * Real.sin (t 5) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hs
    simpa using h₁
  simp [h] at h₂

end E117

/- Apply the obstruction to two entries of the conjugated frame. The four-factor matrix V is missed. -/

open Matrix
namespace E117
noncomputable section

def F := circ (mon ca) (mon cb) (mon cc) (mon cd)
def V := rot (mon cb) (Real.pi/2) * rot (mon cd) (Real.pi/2) *
  rot (mon cc) (Real.pi/2) * rot (mon cb) (Real.pi/2)

theorem Vsymp : symp (mon cj) V :=
  (((rotSymp skewB _).mul (rotSymp skewD _)).mul (rotSymp skewC _)).mul (rotSymp skewB _)

theorem act_neg (u x : M) : act u (-x) = -act u x := by simp [act]

theorem V2 : act V (mon g2) = -mon g3 := by
  simp only [V, act_mul, turnB2, turnC0, turnD3, turnB3, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, one_smul, zero_add, act_neg]

theorem V3 : act V (mon g3) = -mon g4 := by
  simp only [V, act_mul, turnB3, turnC3, turnD0, turnB4, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, one_smul, zero_add, act_neg]

def readAt (b : B) : M →ₗ[ℝ] ℝ where
  toFun x := (x (mk 0 0) b).re
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

def pre1 (x : Angles) : M := gate (mon ca) 0 x
def pre2 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x
def pre3 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x
def pre4 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x
def pre5 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x
def pre6 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x * gate (mon cd) 5 x
def pre7 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x * gate (mon cd) 5 x * gate (mon ca) 6 x
def pre8 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x * gate (mon cd) 5 x * gate (mon ca) 6 x * gate (mon cb) 7 x
def pre9 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x * gate (mon cd) 5 x * gate (mon ca) 6 x * gate (mon cb) 7 x * gate (mon cc) 8 x
def pre10 (x : Angles) : M := gate (mon ca) 0 x * gate (mon cb) 1 x * gate (mon ca) 2 x * gate (mon cc) 3 x * gate (mon ca) 4 x * gate (mon cd) 5 x * gate (mon ca) 6 x * gate (mon cb) 7 x * gate (mon cc) 8 x * gate (mon ca) 9 x

theorem prefixObs (p : M →ₗ[ℝ] ℝ) (x : Angles) :
    (p (act (F x) (mon g2)), p (act (F x) (mon g3))) =
    outputs x (p (mon g0)) (p (mon g1)) (p (mon g2)) (p (mon g3)) (p (mon g4)) := by
  let q0 := pairTurn (x 0) (p (mon g0)) (p (mon g1))
  have h0_0 : p (act (pre1 x) (mon g0)) = q0.1 := by
    simp only [pre1, gate, turnA0, q0, pairTurn, map_add, map_smul, smul_eq_mul]
  have h0_1 : p (act (pre1 x) (mon g1)) = q0.2 := by
    simp only [pre1, gate, turnA1, q0, pairTurn, map_add, map_smul, map_neg, smul_eq_mul, mul_neg, sub_eq_add_neg]
  have h0_2 : p (act (pre1 x) (mon g2)) = p (mon g2) := by
    simp only [pre1, gate, turnA2]
  have h0_3 : p (act (pre1 x) (mon g3)) = p (mon g3) := by
    simp only [pre1, gate, turnA3]
  have h0_4 : p (act (pre1 x) (mon g4)) = p (mon g4) := by
    simp only [pre1, gate, turnA4]
  let q1 := pairTurn (x 1) (q0.1) (p (mon g2))
  have h1_0 : p (act (pre2 x) (mon g0)) = q1.1 := by
    change p (act (pre1 x * rot (mon cb) (x 1)) (mon g0)) = _
    rw [act_mul, turnB0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h0_0, h0_2]
    simp [q1, pairTurn, sub_eq_add_neg]
  have h1_1 : p (act (pre2 x) (mon g1)) = q0.2 := by
    change p (act (pre1 x * rot (mon cb) (x 1)) (mon g1)) = _
    rw [act_mul, turnB1, h0_1]
  have h1_2 : p (act (pre2 x) (mon g2)) = q1.2 := by
    change p (act (pre1 x * rot (mon cb) (x 1)) (mon g2)) = _
    rw [act_mul, turnB2, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h0_0, h0_2]
    simp [q1, pairTurn, sub_eq_add_neg]
  have h1_3 : p (act (pre2 x) (mon g3)) = p (mon g3) := by
    change p (act (pre1 x * rot (mon cb) (x 1)) (mon g3)) = _
    rw [act_mul, turnB3, h0_3]
  have h1_4 : p (act (pre2 x) (mon g4)) = p (mon g4) := by
    change p (act (pre1 x * rot (mon cb) (x 1)) (mon g4)) = _
    rw [act_mul, turnB4, h0_4]
  let q2 := pairTurn (x 2) (q1.1) (q0.2)
  have h2_0 : p (act (pre3 x) (mon g0)) = q2.1 := by
    change p (act (pre2 x * rot (mon ca) (x 2)) (mon g0)) = _
    rw [act_mul, turnA0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h1_0, h1_1]
    simp [q2, pairTurn, sub_eq_add_neg]
  have h2_1 : p (act (pre3 x) (mon g1)) = q2.2 := by
    change p (act (pre2 x * rot (mon ca) (x 2)) (mon g1)) = _
    rw [act_mul, turnA1, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h1_0, h1_1]
    simp [q2, pairTurn, sub_eq_add_neg]
  have h2_2 : p (act (pre3 x) (mon g2)) = q1.2 := by
    change p (act (pre2 x * rot (mon ca) (x 2)) (mon g2)) = _
    rw [act_mul, turnA2, h1_2]
  have h2_3 : p (act (pre3 x) (mon g3)) = p (mon g3) := by
    change p (act (pre2 x * rot (mon ca) (x 2)) (mon g3)) = _
    rw [act_mul, turnA3, h1_3]
  have h2_4 : p (act (pre3 x) (mon g4)) = p (mon g4) := by
    change p (act (pre2 x * rot (mon ca) (x 2)) (mon g4)) = _
    rw [act_mul, turnA4, h1_4]
  let q3 := pairTurn (x 3) (q2.1) (p (mon g3))
  have h3_0 : p (act (pre4 x) (mon g0)) = q3.1 := by
    change p (act (pre3 x * rot (mon cc) (x 3)) (mon g0)) = _
    rw [act_mul, turnC0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h2_0, h2_3]
    simp [q3, pairTurn, sub_eq_add_neg]
  have h3_1 : p (act (pre4 x) (mon g1)) = q2.2 := by
    change p (act (pre3 x * rot (mon cc) (x 3)) (mon g1)) = _
    rw [act_mul, turnC1, h2_1]
  have h3_2 : p (act (pre4 x) (mon g2)) = q1.2 := by
    change p (act (pre3 x * rot (mon cc) (x 3)) (mon g2)) = _
    rw [act_mul, turnC2, h2_2]
  have h3_3 : p (act (pre4 x) (mon g3)) = q3.2 := by
    change p (act (pre3 x * rot (mon cc) (x 3)) (mon g3)) = _
    rw [act_mul, turnC3, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h2_0, h2_3]
    simp [q3, pairTurn, sub_eq_add_neg]
  have h3_4 : p (act (pre4 x) (mon g4)) = p (mon g4) := by
    change p (act (pre3 x * rot (mon cc) (x 3)) (mon g4)) = _
    rw [act_mul, turnC4, h2_4]
  let q4 := pairTurn (x 4) (q3.1) (q2.2)
  have h4_0 : p (act (pre5 x) (mon g0)) = q4.1 := by
    change p (act (pre4 x * rot (mon ca) (x 4)) (mon g0)) = _
    rw [act_mul, turnA0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h3_0, h3_1]
    simp [q4, pairTurn, sub_eq_add_neg]
  have h4_1 : p (act (pre5 x) (mon g1)) = q4.2 := by
    change p (act (pre4 x * rot (mon ca) (x 4)) (mon g1)) = _
    rw [act_mul, turnA1, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h3_0, h3_1]
    simp [q4, pairTurn, sub_eq_add_neg]
  have h4_2 : p (act (pre5 x) (mon g2)) = q1.2 := by
    change p (act (pre4 x * rot (mon ca) (x 4)) (mon g2)) = _
    rw [act_mul, turnA2, h3_2]
  have h4_3 : p (act (pre5 x) (mon g3)) = q3.2 := by
    change p (act (pre4 x * rot (mon ca) (x 4)) (mon g3)) = _
    rw [act_mul, turnA3, h3_3]
  have h4_4 : p (act (pre5 x) (mon g4)) = p (mon g4) := by
    change p (act (pre4 x * rot (mon ca) (x 4)) (mon g4)) = _
    rw [act_mul, turnA4, h3_4]
  let q5 := pairTurn (x 5) (q4.1) (p (mon g4))
  have h5_0 : p (act (pre6 x) (mon g0)) = q5.1 := by
    change p (act (pre5 x * rot (mon cd) (x 5)) (mon g0)) = _
    rw [act_mul, turnD0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h4_0, h4_4]
    simp [q5, pairTurn, sub_eq_add_neg]
  have h5_1 : p (act (pre6 x) (mon g1)) = q4.2 := by
    change p (act (pre5 x * rot (mon cd) (x 5)) (mon g1)) = _
    rw [act_mul, turnD1, h4_1]
  have h5_2 : p (act (pre6 x) (mon g2)) = q1.2 := by
    change p (act (pre5 x * rot (mon cd) (x 5)) (mon g2)) = _
    rw [act_mul, turnD2, h4_2]
  have h5_3 : p (act (pre6 x) (mon g3)) = q3.2 := by
    change p (act (pre5 x * rot (mon cd) (x 5)) (mon g3)) = _
    rw [act_mul, turnD3, h4_3]
  let q6 := pairTurn (x 6) (q5.1) (q4.2)
  have h6_0 : p (act (pre7 x) (mon g0)) = q6.1 := by
    change p (act (pre6 x * rot (mon ca) (x 6)) (mon g0)) = _
    rw [act_mul, turnA0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h5_0, h5_1]
    simp [q6, pairTurn, sub_eq_add_neg]
  have h6_2 : p (act (pre7 x) (mon g2)) = q1.2 := by
    change p (act (pre6 x * rot (mon ca) (x 6)) (mon g2)) = _
    rw [act_mul, turnA2, h5_2]
  have h6_3 : p (act (pre7 x) (mon g3)) = q3.2 := by
    change p (act (pre6 x * rot (mon ca) (x 6)) (mon g3)) = _
    rw [act_mul, turnA3, h5_3]
  let q7 := pairTurn (x 7) (q6.1) (q1.2)
  have h7_0 : p (act (pre8 x) (mon g0)) = q7.1 := by
    change p (act (pre7 x * rot (mon cb) (x 7)) (mon g0)) = _
    rw [act_mul, turnB0, act_add, act_smul, act_smul, map_add, map_smul, map_smul, h6_0, h6_2]
    simp [q7, pairTurn, sub_eq_add_neg]
  have h7_2 : p (act (pre8 x) (mon g2)) = q7.2 := by
    change p (act (pre7 x * rot (mon cb) (x 7)) (mon g2)) = _
    rw [act_mul, turnB2, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h6_0, h6_2]
    simp [q7, pairTurn, sub_eq_add_neg]
  have h7_3 : p (act (pre8 x) (mon g3)) = q3.2 := by
    change p (act (pre7 x * rot (mon cb) (x 7)) (mon g3)) = _
    rw [act_mul, turnB3, h6_3]
  let q8 := pairTurn (x 8) (q7.1) (q3.2)
  have h8_2 : p (act (pre9 x) (mon g2)) = q7.2 := by
    change p (act (pre8 x * rot (mon cc) (x 8)) (mon g2)) = _
    rw [act_mul, turnC2, h7_2]
  have h8_3 : p (act (pre9 x) (mon g3)) = q8.2 := by
    change p (act (pre8 x * rot (mon cc) (x 8)) (mon g3)) = _
    rw [act_mul, turnC3, act_add, act_smul, act_smul, act_neg, map_add, map_smul, map_smul, map_neg, h7_0, h7_3]
    simp [q8, pairTurn, sub_eq_add_neg]
  let q9 := pairTurn (x 9) (q8.1) (q6.2)
  have h9_2 : p (act (pre10 x) (mon g2)) = q7.2 := by
    change p (act (pre9 x * rot (mon ca) (x 9)) (mon g2)) = _
    rw [act_mul, turnA2, h8_2]
  have h9_3 : p (act (pre10 x) (mon g3)) = q8.2 := by
    change p (act (pre9 x * rot (mon ca) (x 9)) (mon g3)) = _
    rw [act_mul, turnA3, h8_3]
  exact Prod.ext h9_2 h9_3

theorem read_eval (b : B) (u : M) : readAt b u = (u (mk 0 0) b).re := rfl

theorem missedV (x : Angles) : F x ≠ V := by
  intro h
  have h₃ := prefixObs (readAt (mk 0 0)) x
  have h₄ := prefixObs (-(readAt (mk 0 1))) x
  rw [h, V2, V3] at h₃ h₄
  apply missed x
  · have he := congrArg Prod.fst h₃.symm
    norm_num [read_eval, mon, g0, g1, g2, g3, g4, ph, show (mk 1 1) ≠ mk 0 0 by decide,
      show (mk 0 1) ≠ mk 0 0 by decide, mk] at he
    exact he
  · have he := h₄.symm
    norm_num [read_eval, mon, g0, g1, g2, g3, g4, ph, show (mk 1 1) ≠ mk 0 1 by decide,
      show (mk 0 0) ≠ mk 0 1 by decide, mk] at he
    exact he

end
end E117

/- Compute the translated columns at one point with a single non-Clifford angle. -/
open Matrix
namespace E117
noncomputable section

def e12 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 0 else mk 0 1) else (if i 1 = 0 then mk 1 0 else mk 1 1)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 3 else 3) else (if i 1 = 0 then 1 else 1))⟩
def e13 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 1 else mk 1 0) else (if i 1 = 0 then mk 0 1 else mk 0 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 0) else (if i 1 = 0 then 2 else 2))⟩
def e14 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 0 else mk 1 1) else (if i 1 = 0 then mk 0 0 else mk 0 1)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 2) else (if i 1 = 0 then 2 else 0))⟩
def e23 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 1 else mk 1 0) else (if i 1 = 0 then mk 0 1 else mk 0 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 3 else 3) else (if i 1 = 0 then 3 else 3))⟩
def e24 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 1 0 else mk 1 1) else (if i 1 = 0 then mk 0 0 else mk 0 1)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 3 else 1) else (if i 1 = 0 then 3 else 1))⟩
def e34 : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 1 else mk 0 0) else (if i 1 = 0 then mk 1 1 else mk 1 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 2) else (if i 1 = 0 then 0 else 2))⟩

def pivot : Angles := ![0, Real.pi/2, 0, Real.pi/2, Real.pi/2, Real.pi/2,
  0, Real.pi/4, 0, 0]

def r : ℝ := Real.sqrt 2 / 2

theorem rot0 (a x : M) : act (rot a 0) x = x := by simp [act, rot]

theorem quarter {J a x y : M} (ha : skew J a) (h1 : a*x = y) (h2 : x*a = -y) :
    act (rot a (Real.pi/2)) x = y := by
  rw [act_turn ha h1 h2, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]

theorem eighth {J a x y : M} (ha : skew J a) (h1 : a*x = y) (h2 : x*a = -y) :
    act (rot a (Real.pi/4)) x = r • x + r • y := by
  rw [act_turn ha h1 h2, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rfl
theorem adBca : act (rot (mon cb) (Real.pi/2)) (mon ca) =
    -mon e12 := by
  apply quarter skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBcc : act (rot (mon cb) (Real.pi/2)) (mon cc) =
    mon e23 := by
  apply quarter skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adCca : act (rot (mon cc) (Real.pi/2)) (mon ca) =
    -mon e13 := by
  apply quarter skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBe13 : act (rot (mon cb) (Real.pi/2)) (mon e13) =
    mon e13 := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adAcd : act (rot (mon ca) (Real.pi/2)) (mon cd) =
    mon e14 := by
  apply quarter skewA
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adCe14 : act (rot (mon cc) (Real.pi/2)) (mon e14) =
    mon e14 := by
  apply act_fixed skewC
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adBe14 : act (rot (mon cb) (Real.pi/2)) (mon e14) =
    mon e14 := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adDca : act (rot (mon cd) (Real.pi/2)) (mon ca) =
    -mon e14 := by
  apply quarter skewD
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adAe14 : act (rot (mon ca) (Real.pi/2)) (mon e14) =
    -mon cd := by
  apply quarter skewA
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adCcd : act (rot (mon cc) (Real.pi/2)) (mon cd) =
    mon e34 := by
  apply quarter skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBe34 : act (rot (mon cb) (Real.pi/2)) (mon e34) =
    mon e34 := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adDcb : act (rot (mon cd) (Real.pi/2)) (mon cb) =
    -mon e24 := by
  apply quarter skewD
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adAe24 : act (rot (mon ca) (Real.pi/2)) (mon e24) =
    mon e24 := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adCe24 : act (rot (mon cc) (Real.pi/2)) (mon e24) =
    mon e24 := by
  apply act_fixed skewC
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adBe24 : act (rot (mon cb) (Real.pi/2)) (mon e24) =
    -mon cd := by
  apply quarter skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBccQ : act (rot (mon cb) (Real.pi/4)) (mon cc) =
    r • (mon cc) + r • (mon e23) := by
  apply eighth skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adDcc : act (rot (mon cd) (Real.pi/2)) (mon cc) =
    -mon e34 := by
  apply quarter skewD
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adDe23 : act (rot (mon cd) (Real.pi/2)) (mon e23) =
    mon e23 := by
  apply act_fixed skewD
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adAe34 : act (rot (mon ca) (Real.pi/2)) (mon e34) =
    mon e34 := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adAe23 : act (rot (mon ca) (Real.pi/2)) (mon e23) =
    mon e23 := by
  apply act_fixed skewA
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adCe34 : act (rot (mon cc) (Real.pi/2)) (mon e34) =
    -mon cd := by
  apply quarter skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adCe23 : act (rot (mon cc) (Real.pi/2)) (mon e23) =
    mon cb := by
  apply quarter skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBcd : act (rot (mon cb) (Real.pi/2)) (mon cd) =
    mon e24 := by
  apply quarter skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBcb : act (rot (mon cb) (Real.pi/2)) (mon cb) =
    mon cb := by
  apply act_fixed skewB
  all_goals simp only [mon_mul]

theorem adBcaQ : act (rot (mon cb) (Real.pi/4)) (mon ca) =
    r • (mon ca) + r • (-mon e12) := by
  apply eighth skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adDe12 : act (rot (mon cd) (Real.pi/2)) (mon e12) =
    mon e12 := by
  apply act_fixed skewD
  all_goals simp only [mon_mul]
  all_goals apply mon_eq; decide

theorem adAe12 : act (rot (mon ca) (Real.pi/2)) (mon e12) =
    -mon cb := by
  apply quarter skewA
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adCcb : act (rot (mon cc) (Real.pi/2)) (mon cb) =
    -mon e23 := by
  apply quarter skewC
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem adBe23 : act (rot (mon cb) (Real.pi/2)) (mon e23) =
    -mon cc := by
  apply quarter skewB
  all_goals simp only [mon_mul, mon_neg]
  all_goals apply mon_eq; decide

theorem col1 : act (pre1 pivot) (mon cb) = mon cb := by
  change act (rot (mon ca) 0) (mon cb) = _
  simp only [rot0]

theorem col2 : act (pre2 pivot) (mon ca) = -mon e12 := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2)) (mon ca) = _
  simp only [act_mul, rot0, act_neg, adBca]

theorem col3 : act (pre3 pivot) (mon cc) = mon e23 := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0) (mon cc) = _
  simp only [act_mul, rot0, adBcc]

theorem col4 : act (pre4 pivot) (mon ca) = -mon e13 := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2)) (mon ca) = _
  simp only [act_mul, rot0, act_neg, adCca, adBe13]

theorem col5 : act (pre5 pivot) (mon cd) = mon e14 := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2) * rot (mon ca) (Real.pi/2)) (mon cd) = _
  simp only [act_mul, rot0, adAcd, adCe14, adBe14]

theorem col6 : act (pre6 pivot) (mon ca) = mon e34 := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2) * rot (mon ca) (Real.pi/2) * rot (mon cd) (Real.pi/2)) (mon ca) = _
  simp only [act_mul, rot0, act_neg, neg_neg, adDca, adAe14, adCcd, adBe34]

theorem col7 : act (pre7 pivot) (mon cb) = mon cd := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2) * rot (mon ca) (Real.pi/2) * rot (mon cd) (Real.pi/2) * rot (mon ca) 0) (mon cb) = _
  simp only [act_mul, rot0, act_neg, neg_neg, adDcb, adAe24, adCe24, adBe24]

theorem col8 : act (pre8 pivot) (mon cc) = r • (mon e24) + r • (mon cb) := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2) * rot (mon ca) (Real.pi/2) * rot (mon cd) (Real.pi/2) * rot (mon ca) 0 * rot (mon cb) (Real.pi/4)) (mon cc) = _
  simp only [act_mul, rot0, act_neg, neg_neg, act_add, act_smul, adBccQ, adDcc, adDe23, adAe34, adAe23, adCe34, adCe23, adBcd, adBcb]

theorem col9 : act (pre9 pivot) (mon ca) = r • (mon e34) + r • (mon cc) := by
  change act (rot (mon ca) 0 * rot (mon cb) (Real.pi/2) * rot (mon ca) 0 * rot (mon cc) (Real.pi/2) * rot (mon ca) (Real.pi/2) * rot (mon cd) (Real.pi/2) * rot (mon ca) 0 * rot (mon cb) (Real.pi/4) * rot (mon cc) 0) (mon ca) = _
  simp only [act_mul, rot0, act_neg, neg_neg, act_add, act_smul, adBcaQ, adDca, adDe12, adAe14, adAe12, adCcd, adCcb, adBe34, adBe23]

end
end E117

/- Recover ten real coefficients from entries in the first two rows. -/
open Matrix MeasureTheory
namespace E117
noncomputable section

def linComb (v : Angles) : M :=
    v 0 • mon ca +
    v 1 • mon cb +
    v 2 • mon cc +
    v 3 • mon cd +
    v 4 • mon e12 +
    v 5 • mon e13 +
    v 6 • mon e14 +
    v 7 • mon e23 +
    v 8 • mon e24 +
    v 9 • mon e34

theorem linInd (v : Angles) (h : linComb v = 0) : ∀ i, v i = 0 := by
  have h0 := congrArg (fun m : M => (m (mk 0 0) (mk 0 0)).im) h
  have h1 := congrArg (fun m : M => (m (mk 0 1) (mk 0 1)).im) h
  have h2 := congrArg (fun m : M => (m (mk 0 0) (mk 0 1)).re) h
  have h3 := congrArg (fun m : M => (m (mk 0 0) (mk 0 1)).im) h
  have h4 := congrArg (fun m : M => (m (mk 0 0) (mk 1 0)).re) h
  have h5 := congrArg (fun m : M => (m (mk 0 0) (mk 1 0)).im) h
  have h6 := congrArg (fun m : M => (m (mk 0 1) (mk 1 1)).re) h
  have h7 := congrArg (fun m : M => (m (mk 0 1) (mk 1 1)).im) h
  have h8 := congrArg (fun m : M => (m (mk 0 0) (mk 1 1)).re) h
  have h9 := congrArg (fun m : M => (m (mk 0 0) (mk 1 1)).im) h
  norm_num [linComb, mon, ca, cb, cc, cd, e12, e13, e14, e23, e24, e34, mk, ph, bitX, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, funext_iff, Fin.forall_fin_two, Fin.add_def] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro i
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> linarith

def coeff (v : Angles) : Angles :=
  ![v 0 / 2, v 1 / 2 + v 8 / 2 * r, v 9 / 2 * r, v 7 / 2,
    -(v 2 / 2), -(v 4 / 2), v 5 / 2, v 3 / 2, v 8 / 2 * r, v 6 / 2 + v 9 / 2 * r]

theorem comboEq (v : Angles) :
    combo (mon ca) (mon cb) (mon cc) (mon cd) pivot v = linComb (coeff v) := by
  change (v 0 / 2) • mon ca +
    act (pre1 pivot) ((v 1 / 2) • mon cb) +
    act (pre2 pivot) ((v 2 / 2) • mon ca) +
    act (pre3 pivot) ((v 3 / 2) • mon cc) +
    act (pre4 pivot) ((v 4 / 2) • mon ca) +
    act (pre5 pivot) ((v 5 / 2) • mon cd) +
    act (pre6 pivot) ((v 6 / 2) • mon ca) +
    act (pre7 pivot) ((v 7 / 2) • mon cb) +
    act (pre8 pivot) ((v 8 / 2) • mon cc) +
    act (pre9 pivot) ((v 9 / 2) • mon ca) = _
  simp only [act_smul, col1, col2, col3, col4, col5, col6, col7, col8, col9, smul_neg,
    smul_add, smul_smul]
  unfold linComb
  change _ = (v 0 / 2) • mon ca + (v 1 / 2 + v 8 / 2 * r) • mon cb +
    (v 9 / 2 * r) • mon cc + (v 7 / 2) • mon cd + (-(v 2 / 2)) • mon e12 +
    (-(v 4 / 2)) • mon e13 + (v 5 / 2) • mon e14 + (v 3 / 2) • mon e23 +
    (v 8 / 2 * r) • mon e24 + (v 6 / 2 + v 9 / 2 * r) • mon e34
  simp only [add_smul, neg_smul]
  abel

theorem coeff_zero (v : Angles) (h : ∀ i, coeff v i = 0) : v = 0 := by
  have hr : r ≠ 0 := by unfold r; positivity
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  have a3 := h 3
  have a4 := h 4
  have a5 := h 5
  have a6 := h 6
  have a7 := h 7
  have a8 := h 8
  have a9 := h 9
  simp [coeff, hr] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  funext j
  fin_cases j <;> simp_all

theorem fullRank :
    (volume : Measure Angles)
      {y | Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun t => entries (F t)) y).toLinearMap) ≠ 10} = 0 := by
  apply circRank skewA skewB skewC skewD pivot
  intro v h
  rw [comboEq] at h
  exact coeff_zero v (linInd _ h)

end
end E117

/- Identify the original two-wire Pauli words and verify both Clifford blocks on every word. -/
open Matrix
namespace E117
noncomputable section

def pauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := fun x y =>
  match a.val with
  | 0 => if x = y then 1 else 0
  | 1 => if x = y then 0 else 1
  | 2 => if x = y then 0 else if x.val = 0 then -Complex.I else Complex.I
  | _ => if x = y then (if x.val = 0 then 1 else -1) else 0

def word (a : Fin 2 → Fin 4) : M := fun x y =>
  Finset.prod Finset.univ (fun q : Fin 2 => pauli (a q) (x q) (y q))

def col (a : Fin 4) (x : Fin 2) : Fin 2 := if a = 1 ∨ a = 2 then x+1 else x
def phase (a : Fin 4) (x : Fin 2) : Fin 4 :=
  if a = 2 then (if x = 0 then 3 else 1) else if a = 3 ∧ x = 1 then 2 else 0

theorem pauliEq (a : Fin 4) (x y : Fin 2) :
    pauli a x y = if col a x = y then ph (phase a x) else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> rfl

def wc (a b : Fin 4) : Code :=
  ⟨fun x i => if i = 0 then col a (x 0) else col b (x 1),
    fun x => phase a (x 0) + phase b (x 1)⟩

theorem wordEq (a : Fin 2 → Fin 4) : word a = mon (wc (a 0) (a 1)) := by
  ext x y
  simp only [word, Fin.prod_univ_two, pauliEq, mon, wc, ph_add]
  have h : (fun i : Fin 2 => if i = 0 then col (a 0) (x 0) else col (a 1) (x 1)) = y ↔
      col (a 0) (x 0) = y 0 ∧ col (a 1) (x 1) = y 1 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [h]
  split_ifs <;> simp_all

def cliff (u : M) : Prop :=
  uᴴ * u = 1 ∧ ∀ a : Fin 2 → Fin 4, ∃ b : Fin 2 → Fin 4,
    u * word a * uᴴ = word b ∨ u * word a * uᴴ = -word b

theorem cliffId : cliff 1 := by
  refine ⟨by simp, fun a => ⟨a, Or.inl (by simp)⟩⟩

def zC : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 0 else mk 0 1) else (if i 1 = 0 then mk 1 0 else mk 1 1)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 0) else (if i 1 = 0 then 0 else 2))⟩
def xC : Code := ⟨(fun i => if i 0 = 0 then (if i 1 = 0 then mk 0 0 else mk 0 1) else (if i 1 = 0 then mk 1 1 else mk 1 0)),
   (fun i => if i 0 = 0 then (if i 1 = 0 then 0 else 0) else (if i 1 = 0 then 0 else 0))⟩
def CZ := mon zC
def CX := mon xC

def normalizes (u : M) (a b : Fin 4) := ∃ v : Fin 2 → Fin 4,
  u * mon (wc a b) * uᴴ = word v ∨ u * mon (wc a b) * uᴴ = -word v

theorem CZstar : CZᴴ = CZ := by
  unfold CZ
  rw [monH (c := zC) (by unfold invPos; decide)]
  apply mon_eq
  decide

theorem CZsq : CZ * CZ = 1 := by
  unfold CZ
  rw [mon_mul, mon_id]
  apply mon_eq
  decide

theorem CZn00 : normalizes CZ 0 0 := by
  refine ⟨![0, 0], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn01 : normalizes CZ 0 1 := by
  refine ⟨![3, 1], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn02 : normalizes CZ 0 2 := by
  refine ⟨![3, 2], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn03 : normalizes CZ 0 3 := by
  refine ⟨![0, 3], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn10 : normalizes CZ 1 0 := by
  refine ⟨![1, 3], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn11 : normalizes CZ 1 1 := by
  refine ⟨![2, 2], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn12 : normalizes CZ 1 2 := by
  refine ⟨![2, 1], Or.inr ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul, mon_neg]
  apply mon_eq
  decide

theorem CZn13 : normalizes CZ 1 3 := by
  refine ⟨![1, 0], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn20 : normalizes CZ 2 0 := by
  refine ⟨![2, 3], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn21 : normalizes CZ 2 1 := by
  refine ⟨![1, 2], Or.inr ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul, mon_neg]
  apply mon_eq
  decide

theorem CZn22 : normalizes CZ 2 2 := by
  refine ⟨![1, 1], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn23 : normalizes CZ 2 3 := by
  refine ⟨![2, 0], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn30 : normalizes CZ 3 0 := by
  refine ⟨![3, 0], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn31 : normalizes CZ 3 1 := by
  refine ⟨![0, 1], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn32 : normalizes CZ 3 2 := by
  refine ⟨![0, 2], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZn33 : normalizes CZ 3 3 := by
  refine ⟨![3, 3], Or.inl ?_⟩
  rw [CZstar, wordEq]
  simp only [CZ, mon_mul]
  apply mon_eq
  decide

theorem CZcliff : cliff CZ := by
  refine ⟨by rw [CZstar, CZsq], ?_⟩
  intro a
  rw [wordEq]
  have hh : ∀ i j, normalizes CZ i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact CZn00
    · exact CZn01
    · exact CZn02
    · exact CZn03
    · exact CZn10
    · exact CZn11
    · exact CZn12
    · exact CZn13
    · exact CZn20
    · exact CZn21
    · exact CZn22
    · exact CZn23
    · exact CZn30
    · exact CZn31
    · exact CZn32
    · exact CZn33
  exact hh _ _

theorem CXstar : CXᴴ = CX := by
  unfold CX
  rw [monH (c := xC) (by unfold invPos; decide)]
  apply mon_eq
  decide

theorem CXsq : CX * CX = 1 := by
  unfold CX
  rw [mon_mul, mon_id]
  apply mon_eq
  decide

theorem CXn00 : normalizes CX 0 0 := by
  refine ⟨![0, 0], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn01 : normalizes CX 0 1 := by
  refine ⟨![0, 1], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn02 : normalizes CX 0 2 := by
  refine ⟨![3, 2], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn03 : normalizes CX 0 3 := by
  refine ⟨![3, 3], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn10 : normalizes CX 1 0 := by
  refine ⟨![1, 1], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn11 : normalizes CX 1 1 := by
  refine ⟨![1, 0], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn12 : normalizes CX 1 2 := by
  refine ⟨![2, 3], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn13 : normalizes CX 1 3 := by
  refine ⟨![2, 2], Or.inr ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul, mon_neg]
  apply mon_eq
  decide

theorem CXn20 : normalizes CX 2 0 := by
  refine ⟨![2, 1], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn21 : normalizes CX 2 1 := by
  refine ⟨![2, 0], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn22 : normalizes CX 2 2 := by
  refine ⟨![1, 3], Or.inr ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul, mon_neg]
  apply mon_eq
  decide

theorem CXn23 : normalizes CX 2 3 := by
  refine ⟨![1, 2], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn30 : normalizes CX 3 0 := by
  refine ⟨![3, 0], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn31 : normalizes CX 3 1 := by
  refine ⟨![3, 1], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn32 : normalizes CX 3 2 := by
  refine ⟨![0, 2], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXn33 : normalizes CX 3 3 := by
  refine ⟨![0, 3], Or.inl ?_⟩
  rw [CXstar, wordEq]
  simp only [CX, mon_mul]
  apply mon_eq
  decide

theorem CXcliff : cliff CX := by
  refine ⟨by rw [CXstar, CXsq], ?_⟩
  intro a
  rw [wordEq]
  have hh : ∀ i j, normalizes CX i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact CXn00
    · exact CXn01
    · exact CXn02
    · exact CXn03
    · exact CXn10
    · exact CXn11
    · exact CXn12
    · exact CXn13
    · exact CXn20
    · exact CXn21
    · exact CXn22
    · exact CXn23
    · exact CXn30
    · exact CXn31
    · exact CXn32
    · exact CXn33
  exact hh _ _

end
end E117

/- Use CZ and CNOT conjugations to recover the ten-rotation circuit in the original coordinates. -/
open Matrix
namespace E117
noncomputable section

def localRot (a : Fin 3) (q : Fin 2) (t : ℝ) : M :=
  (Real.cos (t / 2) : ℂ) • (1 : M) -
    ((Real.sin (t / 2) : ℂ) * Complex.I) •
      word (fun i => if i = q then a.succ else 0)

theorem locEq (a : Fin 3) (q : Fin 2) (t : ℝ) :
    localRot a q t =
      rot (mon (shift 3 (wc (if (0 : Fin 2) = q then a.succ else 0)
        (if (1 : Fin 2) = q then a.succ else 0)))) t := by
  rw [localRot, wordEq, rot, ← mon_scale]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    show ph 3 = -Complex.I from rfl, sub_eq_add_neg, mul_assoc]

theorem conjugateRot (c a : M) (h : c*c = 1) (t : ℝ) :
    c * rot a t * c = rot (c * a * c) t := by
  simp [rot, mul_add, add_mul, h]

theorem locA (t : ℝ) : localRot 0 0 t = rot (mon ca) t := by
  rw [locEq]
  congr 1

theorem locB (t : ℝ) : localRot 1 0 t = rot (mon cb) t := by
  rw [locEq]
  congr 1
  apply mon_eq
  decide

theorem locC (t : ℝ) : CZ * localRot 0 1 t * CZ = rot (mon cc) t := by
  rw [locEq, conjugateRot _ _ CZsq]
  congr 1
  unfold CZ
  rw [mon_mul, mon_mul]
  apply mon_eq
  decide

theorem locD (t : ℝ) : CX * localRot 2 1 t * CX = rot (mon cd) t := by
  rw [locEq, conjugateRot _ _ CXsq]
  congr 1
  unfold CX
  rw [mon_mul, mon_mul]
  apply mon_eq
  decide

theorem jEq : Complex.I • word (fun q => if q.val = 0 then 2 else 0) = mon cj := by
  rw [wordEq, ← show ph 1 = Complex.I from rfl, mon_scale]
  apply mon_eq
  decide

def C : Fin 11 → M := ![1, 1, 1, CZ, CZ, CX, CX, 1, CZ, CZ, 1]
def axes : Fin 10 → Fin 3 := ![0, 1, 0, 0, 0, 2, 0, 1, 0, 0]
def wires : Fin 10 → Fin 2 := ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0]

theorem blocks (i : Fin 11) : cliff (C i) := by
  fin_cases i <;> first | exact cliffId | exact CZcliff | exact CXcliff

def actual (x : Angles) : M :=
  C 0 * (List.ofFn (fun j : Fin 10 => localRot (axes j) (wires j) (x j) * C j.succ)).prod

theorem actual_eq : actual = F := by
  funext x
  simp only [actual, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  change 1 * ((localRot 0 0 (x 0) * 1) * (
    (localRot 1 0 (x 1) * 1) * (
    (localRot 0 0 (x 2) * CZ) * (
    (localRot 0 1 (x 3) * CZ) * (
    (localRot 0 0 (x 4) * CX) * (
    (localRot 2 1 (x 5) * CX) * (
    (localRot 0 0 (x 6) * 1) * (
    (localRot 1 0 (x 7) * CZ) * (
    (localRot 0 1 (x 8) * CZ) * (
    (localRot 0 0 (x 9) * 1) * (1))))))))))) = _
  unfold F circ gate
  rw [← locA, ← locA, ← locA, ← locA, ← locA, ← locB, ← locB, ← locC, ← locC, ← locD]
  simp only [mul_one, one_mul, mul_assoc]

end
end E117
