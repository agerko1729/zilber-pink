import ZilberPink.InertiaScale
import ZilberPink.InertiaScalar

/-!
# Existence of an unramified sheet survives field conjugation
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover

variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {b : Place}
    {σ : ℂ ≃+* ℂ} {f : M.Ω → ℂ} {g : N.Ω → ℂ}

theorem transport_separates (e : M.Conjugate σ N) (he : ∀ x, g (e.map x) = σ (f x))
    {s : punctured P} {t : punctured Q} (ht : t.val = σ s.val)
    (hi : Injective (f ∘ M.S.list s)) : Injective (g ∘ N.S.list t) := by
  intro i j hij
  apply N.S.list_inj
  have h (k : N.S.I) : ∃ u, e.map (M.S.list s u) = N.S.list t k := by
    obtain ⟨x,hx⟩ := e.equiv.surjective (N.S.list t k)
    have hx' : M.π x = s := by
      apply Subtype.ext
      apply σ.injective
      rw [← e.proj,show e.map x = _ from hx,N.S.list_proj,ht]
    obtain ⟨u,rfl⟩ := M.S.list_surj hx'
    exact ⟨u,hx⟩
  obtain ⟨u,hu⟩ := h i
  obtain ⟨v,hv⟩ := h j
  rw [comp_apply,comp_apply,← hu,← hv,he,he] at hij
  rw [← hu,← hv,hi (σ.injective hij)]

theorem transfer_branch (e : M.Conjugate σ N) (hf : M.S.Controlled f) (hg : N.S.Controlled g)
    (he : ∀ x, g (e.map x) = σ (f x)) {s : punctured P} {v : punctured Q}
    (hv : v.val = σ s.val) (hi : Injective (f ∘ M.S.list s)) (h : HasBranch M b) :
    HasBranch N (b.conjugate σ) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨k,u,hu,hu'⟩ := scaled_branch hf hF
  obtain ⟨p,hp,hd⟩ := coordinate_equation M hf
  have hx : ∀ᶠ t in 𝓝[≠] (0:ℂ), Equation.atPair p (b.input t) (u t / t^k) = 0 ∧
      Equation.atPair p.derivative (b.input t) (u t / t^k) ≠ 0 := by
    filter_upwards [hF,hu',eventually_separates M hf hi b] with t ht ht' hin
    rw [ht',← ht.2]
    exact ⟨(hp _ _).mpr ⟨F t,rfl,rfl⟩,hd (F t) (hin _ ht.2)⟩
  obtain ⟨l,hl,hl'⟩ := Equation.scaled_root b k p σ hu hx
  apply branch_of_scalar N hg.continuous (g := fun t => l t / t^k)
  have hj := transport_separates e he hv hi
  filter_upwards [hl.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hl',
    (b.conjugate σ).avoids (P.finite_toSet.image σ),
    eventually_separates N hg hj (b.conjugate σ),self_mem_nhdsWithin] with t ht ht' hp' hsep hn
  refine ⟨ht.continuousAt.div (continuousAt_id.pow k) (pow_ne_zero _ hn),?_⟩
  obtain ⟨a,ha⟩ := σ.surjective ((b.conjugate σ).input t)
  obtain ⟨w,hw⟩ := σ.surjective (l t/t^k)
  have hpa : a ∈ punctured P := fun h => hp' ⟨a,h,ha⟩
  rw [← ha,← hw,Equation.atPair_twist,map_eq_zero] at ht'
  obtain ⟨x,hx,hx'⟩ := (hp ⟨a,hpa⟩ w).mp ht'
  have hv' : (N.π (e.map x)).val = (b.conjugate σ).input t := by rw [e.proj,hx,ha]
  exact ⟨e.map x,hv',by rw [he,hx',hw],hsep _ hv'⟩


end
end ZilberPink.RiemannCover.Inertia
