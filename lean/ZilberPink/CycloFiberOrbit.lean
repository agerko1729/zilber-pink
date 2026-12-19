import ZilberPink.CycloPencil
import ZilberPink.CycloSeparated
import ZilberPink.LocalPacketMass

/-!
# Transitivity in a finite cover after cyclotomic specialization
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

open Precision.LineApprox.LocalPacket (Transitive aut_root)

private theorem unique_factor {s : Finset ℂ} {p : ℂ → Polynomial ℂ} (h : (∏ x ∈ s, p x).Separable)
    {x y z : ℂ} (hx : x ∈ s) (hy : y ∈ s) (h₁ : (p x).eval z = 0) (h₂ : (p y).eval z = 0) : x = y := by
  classical
  by_contra hn
  have hd : p x * p y ∣ ∏ x ∈ s, p x := by
    rw [← Finset.prod_pair hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  obtain ⟨a,b,he⟩ := (h.of_dvd hd).isCoprime
  have hh := congrArg (fun p : Polynomial ℂ => p.eval z) he
  simp [h₁,h₂] at hh


variable {E : CoeffField} {F : Polynomial (Polynomial E)} {Q R : Polynomial E}

theorem map_value (F : Polynomial (Polynomial E)) (x : ℂ) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ a : E, τ (a:ℂ) = a) : (atValue F x).map τ.toRingHom = atValue F (τ x) := by
  unfold atValue
  rw [Polynomial.map_map]
  have he : τ.toRingHom.comp (eval₂RingHom (algebraMap E ℂ) x) = eval₂RingHom (algebraMap E ℂ) (τ x) := by
    apply RingHom.ext
    intro q
    change τ.toRingHom (q.eval₂ (algebraMap E ℂ) x) = _
    rw [hom_eval₂,show τ.toRingHom.comp (algebraMap E ℂ) = algebraMap E ℂ from RingHom.ext hτ]
    rfl
  rw [he]

theorem aut_value {x y : ℂ} (τ : ℂ ≃+* ℂ) (hτ : ∀ a : E, τ (a:ℂ) = a)
    (h : (atValue F x).eval y = 0) : (atValue F (τ x)).eval (τ y) = 0 := by
  rw [← map_value F x τ hτ,eval_map]
  change (atValue F x).eval₂ τ.toRingHom (τ.toRingHom y) = 0
  rw [eval₂_at_apply,h,map_zero]

variable (hq : Q.Monic) (hd : R.natDegree < Q.natDegree) {ζ : ℂ} [NumberField (join E ζ)]
include hq hd

theorem transitive_of_push (hq' : Irreducible (specialize (pencil Q R) ζ))
    (h : Irreducible (specialize (push Q R F) ζ)) {x : ℂ} (hx : (equation Q R ζ).eval x = 0) :
    (atValue F x).Separable ∧ Transitive E x (atValue F x) := by
  let K := join E ζ
  have hs : (equation Q R ζ).Separable := by rw [← at_pencil,← view_specialize]; exact hq'.separable.map
  let S : Finset ℂ := ⟨(equation Q R ζ).roots,nodup_roots hs⟩
  have hmem (x : ℂ) : x ∈ S ↔ (equation Q R ζ).eval x = 0 := mem_roots (equation_degree hq hd ζ).monic.ne_zero
  have hS : (∏ x ∈ S, atValue F x).Separable := by
    change ((equation Q R ζ).roots.map (atValue F)).prod.Separable
    rw [← push_product hq hd,← view_specialize]
    exact h.separable.map
  have hx' := (hmem x).mpr hx
  refine ⟨hS.of_dvd (Finset.dvd_prod_of_mem _ hx'),?_⟩
  intro y v hy hv
  have H (y : ℂ) (hy : (atValue F x).eval y = 0) :
      ((specialize (push Q R F) ζ).map (algebraMap K ℂ)).eval y = 0 := by
    rw [view_specialize,push_root hq hd]
    exact ⟨x,hx,hy⟩
  obtain ⟨τ,hτ,he⟩ := aut_root h (H y hy) (H v hv)
  have hE (a : E) : τ (a:ℂ) = a := hτ ⟨a,(show E ≤ K from le_sup_left) a.property⟩
  have ht : τ ζ = ζ := hτ (parameter E ζ)
  have he' : τ x ∈ S := by
    rw [hmem,← at_pencil,← ht]
    apply aut_value τ hE
    rwa [at_pencil]
  have hv' := aut_value τ hE hy
  rw [he] at hv'
  exact ⟨τ,hE,unique_factor hS he' hx' hv' hv,he⟩

omit hq hd

theorem transitive_unshift {x : ℂ} {b : ℕ} (h : Transitive E x (atValue (shift F b) x)) :
    Transitive E x (atValue F x) := by
  intro y v hy hv
  have he (y : ℂ) : (atValue (shift F b) x).eval (y-b*x) = (atValue F x).eval y := by
    rw [shift_eval,sub_add_cancel]
  obtain ⟨τ,hτ,hx,he'⟩ := h _ _ ((he y).trans hy) ((he v).trans hv)
  rw [map_sub,map_mul,map_natCast,hx] at he'
  exact ⟨τ,hτ,hx,sub_left_inj.mp he'⟩

end
end ZilberPink.CycloSpecialization
