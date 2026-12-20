import ZilberPink.SchneiderEntry
import ZilberPink.SchneiderPole
import ZilberPink.RatioLogFormat

/-!
# A fixed algebraic field of definition and bounded composita
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open IntermediateField

private theorem eventually_sized {K : Type} [Field K] [NumberField K] {u : K} (h : IsIntegral ℤ u) :
    ∀ᶠ m : ℕ in atTop, Sized u m := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (Height.mulHeight₁ u))] with m hm
  exact ⟨h,fun σ => (HeightBox.norm_embedding_le_mulHeight₁ σ _).trans hm⟩

private theorem shared {K : Type} [Field K] [NumberField K] (x y z : K) :
    ∃ a : ℕ, 0 < a ∧ IsIntegral ℤ ((a:K)*x) ∧ IsIntegral ℤ ((a:K)*y) ∧ IsIntegral ℤ ((a:K)^2*z) := by
  obtain ⟨p,hp,_,hx⟩ := ProjectiveHeight.exists_denominator x
  obtain ⟨q,hq,_,hy⟩ := ProjectiveHeight.exists_denominator y
  obtain ⟨r,hr,_,hz⟩ := ProjectiveHeight.exists_denominator z
  have h (i : ℕ) : IsIntegral ℤ (i:K) := (integralClosure ℤ K).natCast_mem _
  refine ⟨p*q*r,by positivity,?_,?_,?_⟩
  · convert (h (q*r)).mul hx using 1
    push_cast
    ring
  · convert (h (p*r)).mul hy using 1
    push_cast
    ring
  convert (h (p^2*q^2*r)).mul hz using 1
  push_cast
  ring

private theorem fixed_field {x y z : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (hz : IsAlgebraic ℚ z) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  let X := ℚ⟮x⟯
  let Y := ℚ⟮y⟯
  let Z := ℚ⟮z⟯
  have : FiniteDimensional ℚ X := adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional ℚ Y := adjoin.finiteDimensional hy.isIntegral
  have : FiniteDimensional ℚ Z := adjoin.finiteDimensional hz.isIntegral
  let K := X ⊔ Y ⊔ Z
  have : NumberField K := NumberField.of_module_finite ℚ K
  exact ⟨K,inferInstance,(show X ≤ K from le_sup_left.trans le_sup_left) (mem_adjoin_simple_self ℚ x),
    (show Y ≤ K from le_sup_right.trans le_sup_left) (mem_adjoin_simple_self ℚ y),
    (show Z ≤ K from le_sup_right) (mem_adjoin_simple_self ℚ z)⟩

def Seed.Matches {K : Type} [Field K] {m : ℕ} (F : Seed K m) (σ : K →+* ℂ) (D : Curve) (u β : ℂ) : Prop :=
  σ F.x = F.a*D.xFn u ∧ σ F.y = F.a*D.yFn u ∧ σ F.h = (F.a:ℂ)^2*(-D.G/2) ∧ σ F.b = F.d*β

theorem Curve.Center.fields {D : Curve} (u : D.Center) (d : ℕ) :
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop, ∀ β, Bounded β d m →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (F : Seed K m),
        Module.finrank ℚ K ≤ k ∧ F.Matches (algebraMap K ℂ) D u.z β := by
  have hg : IsAlgebraic ℚ (-D.G/2) := by
    rw [div_eq_mul_inv]
    exact D.algebraic₂.neg.mul (show IsIntegral ℚ (2:ℂ) from (integralClosure ℚ ℂ).natCast_mem 2).isAlgebraic.inv
  obtain ⟨K,hK,hx,hy,hz⟩ := fixed_field u.hx_alg u.hy_alg hg
  letI := hK
  let x : K := ⟨_,hx⟩
  let y : K := ⟨_,hy⟩
  let z : K := ⟨_,hz⟩
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := shared x y z
  refine ⟨Module.finrank ℚ K * d,?_⟩
  filter_upwards [eventually_sized h₁,eventually_sized h₂,eventually_sized h₃,eventually_ge_atTop a]
    with m h₁ h₂ h₃ hA β hβ
  obtain ⟨E,hE,v,hv,he,t,ht,ht',ht''⟩ := hβ
  letI := hE
  let L := K ⊔ E
  have : NumberField L := NumberField.of_module_finite ℚ L
  let f := (IntermediateField.inclusion (show K ≤ L from le_sup_left)).toRingHom
  let g := (IntermediateField.inclusion (show E ≤ L from le_sup_right)).toRingHom
  let F : Seed L m := ⟨a,t,_,_,_,_,ha,ht,hA.trans (Nat.lt_two_pow_self.le),ht',
    h₁.map f,h₂.map f,h₃.map f,ht''.map g⟩
  refine ⟨L,inferInstance,F,(finrank_sup_le K E).trans (Nat.mul_le_mul_left _ he),rfl,rfl,rfl,?_⟩
  change (t:ℂ)*(v:ℂ) = t*β
  rw [hv]

end
end ZilberPink.Schneider
