import ZilberPink.CuspBranchesProduct
import ZilberPink.CuspBalanceLeading

/-!
# Consequences of a polynomial equation with several cusp slopes
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

open AtInfinity Polynomial

variable {I : Type} [Fintype I]

def relation (d e : I → ℕ) (u : I → ℂ) (P Q : Polynomial ℂ) (R : Bivar) : Bivar :=
  ((P.map C)*C Q) * (∏ i, binomial (d i) (e i) (u i) 0) - R

theorem value_relation (d e : I → ℕ) (u : I → ℂ) (P Q : Polynomial ℂ) (R : Bivar) (x y : ℂ) :
    value (relation d e u P Q R) x y = P.eval x * Q.eval y * product d e u x y - value R x y := by
  have he : (evalRingHom y).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  let f : Bivar →+* ℂ := eval₂RingHom (evalRingHom y) x
  have hv (i : I) : f (binomial (d i) (e i) (u i) 0) = x^d i - u i*y^e i := by
    change value _ x y = _
    rw [value_binomial,value,eval₂_zero,sub_zero]
  have hp : f (P.map C) = P.eval x := by
    change (P.map C).eval₂ (evalRingHom y) x = _
    rw [eval₂_map,he]
    rfl
  have hq : f (C Q) = Q.eval y := eval₂_C _ _
  change f (relation d e u P Q R) = _
  simp only [relation,map_sub,map_mul,map_prod,hp,hq,hv]
  rfl

theorem value_twisted_relation (σ : ℂ ≃+* ℂ) (d e : I → ℕ) (u : I → ℂ) (P Q : Polynomial ℂ)
    (R : Bivar) (x y : ℂ) :
    value (AtInfinity.twist σ (relation d e u P Q R)) x y =
      (P.map σ.toRingHom).eval x * (Q.map σ.toRingHom).eval y * product d e (σ ∘ u) x y -
        value (AtInfinity.twist σ R) x y := by
  obtain ⟨v,rfl⟩ := σ.surjective x
  obtain ⟨w,rfl⟩ := σ.surjective y
  rw [value_twist,value_relation,eval_twist,eval_twist,value_twist]
  simp only [product,Function.comp_apply,map_sub,map_mul,map_prod,map_pow]

def Controlled (B : ℕ) (x y : ℂ) : Prop :=
  discIndex x ≤ B ∨ discIndex y ≤ B ∨ Matched B (jInvariant x) (jInvariant y)

theorem Controlled.of_map {A B : ℕ} {x y : ℂ} {σ : ℂ ≃+* ℂ} (h : Controlled A (σ x) (σ y))
    (hx : x ∈ exceptional) (hy : y ∈ exceptional) (hle : A ≤ B) : Controlled B x y := by
  unfold Controlled at h
  rw [discIndex_stable hx,discIndex_stable hy,← map_jInvariant,← map_jInvariant] at h
  rcases h with h | h | h
  · exact .inl (h.trans hle)
  · exact .inr (.inl (h.trans hle))
  exact .inr (.inr ((h.of_map σ).mono hle))

variable {d e : I → ℕ} {u : I → ℂ} {P Q : Polynomial ℂ} {R : Bivar}

structure Admissible (d e : I → ℕ) (u : I → ℂ) (P Q : Polynomial ℂ) (R : Bivar) : Prop where
  left_pos : ∀ i, 0 < d i
  right_pos : ∀ i, 0 < e i
  unit : ∀ (σ : ℂ ≃+* ℂ) i, ‖σ (u i)‖ = 1
  left : Axis P
  right : Axis Q
  lower : Lower d e P.natDegree Q.natDegree R

theorem Admissible.twisted (h : Admissible d e u P Q R) (σ : ℂ ≃+* ℂ) :
    ∃ B : ℕ, ∀ (n : ℕ) (x y : ℂ), Dominant n x y →
      value (AtInfinity.twist σ (relation d e u P Q R)) (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨B,K,k,hK,hb⟩ := gap_axes h.left_pos h.right_pos (h.left.map σ) (h.right.map σ)
  simp only [natDegree_map_eq_of_injective (f:=σ.toRingHom) σ.injective] at hb
  have hs := (h.lower.twist σ).small K hK k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and hs)
  refine ⟨max B N,fun n x y hxy hh => ?_⟩
  by_cases hx : discIndex x ≤ max B N
  · exact .inl hx
  by_cases hy : discIndex y ≤ max B N
  · exact .inr (.inl hy)
  refine .inr (.inr ?_)
  by_contra hn
  obtain ⟨hl,hr⟩ := hN n (by have := hxy.2.2.1; omega)
  have hu := hl x y hxy (by omega) (by omega) (fun hm => hn (hm.mono (le_max_left ..))) (σ ∘ u) (h.unit σ)
  rw [value_twisted_relation,sub_eq_zero] at hh
  rw [hh] at hu
  exact (hr _ _ hxy.size).not_ge hu

theorem Admissible.controlled (h : Admissible d e u P Q R) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional,
      value (relation d e u P Q R) (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨U,hU,hu⟩ := finite_twists (relation d e u P Q R)
  choose b hb using h.twisted
  obtain ⟨B,hB⟩ := (hU.image b).bddAbove
  refine ⟨B,fun x hx y hy hxy => ?_⟩
  obtain ⟨σ,hσ⟩ := exists_dominant hx hy
  obtain ⟨τ,hτ,H⟩ := hu σ
  exact (hb τ _ _ _ hσ (H x hx y hy hxy)).of_map hx hy (hB ⟨τ,hτ,rfl⟩)

end
end ZilberPink.Legendre.CuspBranches
