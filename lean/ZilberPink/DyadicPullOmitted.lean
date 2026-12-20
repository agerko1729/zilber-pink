import ZilberPink.GaloisFunctionField
import ZilberPink.LieDescentScalar

/-! Two omitted algebraic values force arithmeticity of a nonconstant rational function with algebraic punctures. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Fuchsian
namespace PlaneFunction

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)

include hp in
private theorem polynomial_scalar (σ : ArithmeticAut) (p : Polynomial ℂ) (hn : p ≠ 0)
    (h : ∀ z ∉ P, p.eval z ≠ 0) (t : ℂ) :
    p.eval (σ t) = (p.leadingCoeff / σ p.leadingCoeff) * σ (p.eval t) := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hk (a : ℂ) (ha : a ∈ p.roots) : σ a = a := by
    apply σ.fix
    apply hp
    by_contra he
    exact h a he (Polynomial.isRoot_of_mem_roots ha)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,(IsAlgClosed.splits p).eval_eq_prod_roots,
    map_mul,←mul_assoc,div_mul_cancel₀ _ ((map_ne_zero σ).mpr hl),map_multiset_prod,Multiset.map_map]
  refine congrArg (fun s : Multiset ℂ => p.leadingCoeff * s.prod) (Multiset.map_congr rfl ?_)
  intro a ha
  simp only [comp_apply,map_sub,hk a ha]

theorem denominator_ne : F.b ≠ 0 := by
  obtain ⟨z,hz⟩ := P.finite_toSet.infinite_compl.nonempty
  intro h
  simpa only [h,Polynomial.eval_zero,ne_eq,not_true_eq_false] using F.nonzero z hz

include hp in
private theorem omitted_scalar (σ : ArithmeticAut) {u : ℂ} (hu : u ∈ Q) (ha : IsAlgebraic ℚ u) :
    ∃ k : ℂ, ∀ t ∉ P, F.val (σ t) - u = k * (σ (F.val t) - u) := by
  let p := F.a - Polynomial.C u * F.b
  have he (t) (ht : t ∉ P) : F.val t - u = p.eval t / F.b.eval t := by
    simp only [p,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,sub_div,mul_div_cancel_right₀ _ (F.nonzero t ht)]
    rfl
  have hn (t) (ht : t ∉ P) : p.eval t ≠ 0 := by
    intro h
    have hk := he t ht
    rw [h,zero_div,sub_eq_zero] at hk
    exact F.avoids _ ht (show F.val t ∈ Q from hk.symm ▸ hu)
  have h₀ : p ≠ 0 := by
    obtain ⟨z,hz⟩ := P.finite_toSet.infinite_compl.nonempty
    intro h
    simpa only [h,Polynomial.eval_zero,ne_eq,not_true_eq_false] using hn z hz
  refine ⟨(p.leadingCoeff/σ p.leadingCoeff) / (F.b.leadingCoeff/σ F.b.leadingCoeff),fun t ht => ?_⟩
  rw [he _ (off_arithmetic hp σ ht),polynomial_scalar hp σ p h₀ hn,polynomial_scalar hp σ F.b F.denominator_ne F.nonzero,
    mul_div_mul_comm,←map_div₀,←he _ ht,map_sub,σ.fix ha]

include hp in
theorem equivariant_of_omitted (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) (hq' : 1 < Q.card)
    (hn : ∃ x y : punctured P, F.val x.val ≠ F.val y.val)
    (σ : ArithmeticAut) (t : ℂ) (ht : t ∉ P) : F.val (σ t) = σ (F.val t) := by
  obtain ⟨u,hu,v,hv,he⟩ := Finset.one_lt_card.mp hq'
  obtain ⟨a,ha⟩ := F.omitted_scalar hp σ hu (hq _ hu)
  obtain ⟨b,hb⟩ := F.omitted_scalar hp σ hv (hq _ hv)
  obtain ⟨x,y,hxy⟩ := hn
  have hk : (a-b) * (σ (F.val x.val)-σ (F.val y.val)) = 0 := by
    linear_combination -ha _ x.property + hb _ x.property + ha _ y.property - hb _ y.property
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr (σ.injective.ne hxy)))
  subst b
  have hi : (a-1)*(u-v) = 0 := by linear_combination ha t ht - hb t ht
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr he))
  simpa [h] using ha t ht

include hp in
theorem exists_algebraic (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) (hq' : 1 < Q.card)
    (hn : ∃ x y : punctured P, F.val x.val ≠ F.val y.val) :
    ∃ G : PlaneFunction P Q, G.Algebraic ∧ ∀ t ∉ P, G.val t = F.val t := by
  let k := F.b.leadingCoeff
  have hk : k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr F.denominator_ne
  let a := F.a * Polynomial.C k⁻¹
  let b := F.b * Polynomial.C k⁻¹
  have hb (t) : b.eval t = F.b.eval t / k := by simp [b,div_eq_mul_inv]
  have hB (σ : ArithmeticAut) (t) : b.eval (σ t) = σ (b.eval t) := by
    rw [hb,hb,polynomial_scalar hp σ F.b F.denominator_ne F.nonzero,map_div₀]
    change k / σ k * _ / k = _
    rw [div_mul_eq_mul_div,mul_comm k,div_right_comm,mul_div_cancel_right₀ _ hk]
  have hd (t) (ht : t ∉ P) : b.eval t ≠ 0 := by rw [hb];exact div_ne_zero (F.nonzero _ ht) hk
  have ha (t) (ht : t ∉ P) : a.eval t = F.val t * b.eval t := by
    simp only [a,Polynomial.eval_mul,Polynomial.eval_C,PlaneFunction.val,hb]
    rw [div_mul_div_cancel₀ (F.nonzero _ ht),div_eq_mul_inv]
  have hA (σ : ArithmeticAut) (t) (ht : t ∉ P) : a.eval (σ t) = σ (a.eval t) := by
    rw [ha _ (off_arithmetic hp σ ht),ha _ ht,map_mul,hB,F.equivariant_of_omitted hp hq hq' hn σ t ht]
  have he (t) (ht : t ∉ P) : a.eval t / b.eval t = F.val t :=
    (div_eq_iff (hd t ht)).mpr (ha t ht)
  let G : PlaneFunction P Q := ⟨a,b,hd,fun t ht => by rw [he t ht];exact F.avoids _ ht⟩
  exact ⟨G,⟨algebraic_coefficients_of_equivariant hp hA,
    algebraic_coefficients_of_equivariant hp (fun σ t _ => hB σ t)⟩,he⟩

end PlaneFunction

end
end ZilberPink.RiemannCover
