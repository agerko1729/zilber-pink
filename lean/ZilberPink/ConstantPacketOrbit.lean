import ZilberPink.ConstantPacketIndex

/-!
# Irreducible polynomial fibers with fixed constants

The index of the subgroup fixing the extra constants
need only be coprime to the relevant polynomial
degree, regardless of the heights of the constants.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

private theorem eval_aut (f : Polynomial ℤ) (σ : ℂ ≃+* ℂ) (x : ℂ) :
    σ ((poly f).eval x) = (poly f).eval (σ x) := by
  have he : (poly f).map σ.toRingHom = poly f := by
    unfold poly
    rw [Polynomial.map_map,Subsingleton.elim (σ.toRingHom.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  change σ.toRingHom _ = _
  rw [← eval₂_at_apply,← eval_map,he]
  rfl

private theorem aut_root_constants {E : CoeffField} {f : Polynomial ℤ} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hc : f.natDegree.Coprime (fixedAut E).index) {x y : ℂ} {a : ℝ} (ha : (poly f).eval (a:ℂ) = 0)
    (hx : (poly f).eval x = 0) (hy : (poly f).eval y = 0) :
    ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧ (∀ w : E, σ (w:ℂ) = w) ∧ σ x = y := by
  let S : Finset ℂ := ⟨(poly f).roots,nodup_roots (poly_separable hf hd)⟩
  have hS (v : ℂ) : v ∈ S ↔ (poly f).eval v = 0 := mem_roots (poly_ne hf.ne_zero)
  have hs : S.card = f.natDegree := (IsAlgClosed.splits (poly f)).natDegree_eq_card_roots.symm.trans (degree_poly f)
  have he : MulAction.orbit gaussianAut x = (S:Set ℂ) := by
    ext v
    constructor
    · rintro ⟨σ,rfl⟩
      apply (hS _).mpr
      change (poly f).eval (σ.val x) = 0
      rw [← eval_aut,hx,map_zero]
    · intro h
      obtain ⟨σ,hi,hσ⟩ := aut_root_gaussian hf hd ha hx ((hS _).mp h)
      exact ⟨⟨σ,hi⟩,hσ⟩
  have hh := orbit_eq_of_coprime (fixedAut E) x (by rw [he]; exact S.finite_toSet)
    (by rwa [he,Set.ncard_coe_finset,hs])
  have ht : y ∈ MulAction.orbit (fixedAut E) x := by rw [hh,he]; exact (hS y).mpr hy
  obtain ⟨σ,hσ⟩ := ht
  exact ⟨σ.val.val,σ.val.property,σ.property,hσ⟩

theorem cover_fiber_constants {E : CoeffField} {m : ℕ} {q p : Polynomial ℤ} (hq : q.natDegree < m)
    (hc : (perturbed m q).eval 0 < 0) (hp : ramified p)
    (hm : m.Coprime (fixedAut E).index) (hd : p.natDegree.Coprime (fixedAut E).index)
    {z x y : ℂ} (hz : (poly (perturbed m q)).eval z = 0) (hx : (poly p).eval x = z) (hy : (poly p).eval y = z) :
    ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧ (∀ w : E, σ (w:ℂ) = w) ∧ σ z = z ∧ σ x = y := by
  let f := (perturbed m q).comp p
  have hf : f.Monic := (perturbed_monic hq).comp hp.1 hp.2.1.ne'
  have he : f.natDegree = m*p.natDegree := by unfold f; rw [natDegree_comp,perturbed_degree hq]
  have hpos : 0 < f.natDegree := he.symm ▸ Nat.mul_pos (by omega) hp.2.1
  obtain ⟨a,ha⟩ := exists_real_root hf hpos (by simpa only [f,eval_comp,hp.2.2.1] using hc)
  have hv (x : ℂ) (hx : (poly p).eval x = z) : (poly f).eval x = 0 := by
    unfold poly f
    rw [map_comp,eval_comp,hx]
    exact hz
  obtain ⟨σ,hσ,hE,hxy⟩ := aut_root_constants (perturbed_irreducible hq hp) hpos.ne'
    (he.symm ▸ hm.mul_left hd) ha (hv x hx) (hv y hy)
  have he := eval_aut p σ x
  rw [hx,hxy,hy] at he
  exact ⟨σ,hσ,hE,he,hxy⟩

end
end ZilberPink.Precision.LineApprox
