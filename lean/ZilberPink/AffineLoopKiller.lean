import ZilberPink.AffineLoopVertical
import ZilberPink.AffineLoopReturns
import ZilberPink.PeriodRationalProjection

/-!
# Constructible dominant parameter sets on which loops return every sheet
-/

namespace ZilberPink.PathCover

open Set Function Coordinates PolynomialOpen AffineTest
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {n : ℕ} {p : PrimeChart.Pol n}

structure LoopKiller (π : Ω → PolyRegion p) where
  I : Type
  [fin : Finite I]
  S : Set (I → ℂ)
  f : Fin n → I
  test : Test S
  lands : ∀ x ∈ S, MvPolynomial.eval (x ∘ f) p ≠ 0
  large : ¬ IsMeagre ((fun x => x ∘ f) '' S)
  close : ∀ (x : S) (γ : Path x x) (τ : unitInterval → Ω), Continuous τ →
    (∀ t, (π (τ t)).val = (γ t).val ∘ f) → τ 1 = τ 0

attribute [instance] LoopKiller.fin

def coordinateMap {I J : Type} (q : I → J) {S : Set (J → ℂ)} {T : Set (I → ℂ)}
    (h : ∀ t ∈ S, t ∘ q ∈ T) : C(S,T) where
  toFun x := ⟨x.val ∘ q,h _ x.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (q i)).comp continuous_subtype_val

namespace LoopKiller

variable {π : Ω → PolyRegion p} (D : LoopKiller π)

def proj : C(D.S,PolyRegion p) :=
  ⟨fun x => ⟨x.val ∘ D.f,D.lands _ x.property⟩,
    by apply Continuous.subtype_mk; exact continuous_pi fun j => (continuous_apply (D.f j)).comp continuous_subtype_val⟩

theorem returns (hπ : IsCoveringMap π) {x : D.S} (γ : Path x x) :
    Returns hπ (Path.Homotopic.Quotient.mk (γ.map D.proj.continuous)) :=
  (returns_iff _ _).mpr fun τ hc he => D.close x γ τ hc (fun t => congrArg Subtype.val (he t))

private theorem recode_large {m : ℕ} (e : D.I ≃ Fin m) :
    ¬ IsMeagre ((fun x : Vec m => x ∘ e ∘ D.f) '' ((fun x => x ∘ e) ⁻¹' D.S)) := by
  intro hm
  refine D.large (hm.mono ?_)
  rintro _ ⟨x,hx,rfl⟩
  have he : (x ∘ e.symm) ∘ e = x := funext fun j => congrArg x (e.symm_apply_apply j)
  exact ⟨x ∘ e.symm,show (x ∘ e.symm) ∘ e ∈ D.S by rw [he]; exact hx,congrArg (fun u => u ∘ D.f) he⟩

private theorem recode_close {m : ℕ} (e : D.I → Fin m)
    (x : ↥((fun y : Vec m => y ∘ e) ⁻¹' D.S)) (γ : Path x x) (τ : unitInterval → Ω)
    (hc : Continuous τ) (he : ∀ t, (π (τ t)).val = (γ t).val ∘ e ∘ D.f) : τ 1 = τ 0 := by
  let S := (fun y : Vec m => y ∘ e) ⁻¹' D.S
  let i : C(S,D.S) := coordinateMap e (fun _ hx => hx)
  apply D.close (i x) (γ.map i.continuous) τ hc
  intro t
  change (π (τ t)).val = (γ t).val ∘ e ∘ D.f
  exact he t

include D in
private theorem recode_aux {m : ℕ} (e : D.I ≃ Fin m) : ∃ (k : ℕ) (S : Set (Vec k)) (f : Fin n → Fin k),
    AffineTest.Test S ∧ (∀ x ∈ S, MvPolynomial.eval (x ∘ f) p ≠ 0) ∧
    ¬ IsMeagre ((fun x => x ∘ f) '' S) ∧
    ∀ (x : S) (γ : Path x x) (τ : unitInterval → Ω), Continuous τ →
      (∀ t, (π (τ t)).val = (γ t).val ∘ f) → τ 1 = τ 0 := by
  let g := fun x : Vec m => x ∘ e
  let S := g ⁻¹' D.S
  have h : Test S := D.test.preimage fun i => Expression.proj (e i)
  exact ⟨m,S,e ∘ D.f,h,fun x hx => D.lands (g x) hx,D.recode_large e,D.recode_close e⟩

include D in
theorem recode : ∃ (k : ℕ) (S : Set (Vec k)) (f : Fin n → Fin k),
    AffineTest.Test S ∧ (∀ x ∈ S, MvPolynomial.eval (x ∘ f) p ≠ 0) ∧
    ¬ IsMeagre ((fun x => x ∘ f) '' S) ∧
    ∀ (x : S) (γ : Path x x) (τ : unitInterval → Ω), Continuous τ →
      (∀ t, (π (τ t)).val = (γ t).val ∘ f) → τ 1 = τ 0 := by
  letI := Fintype.ofFinite D.I
  exact recode_aux D (Fintype.equivFin D.I)

end LoopKiller

theorem loopKiller_zero {q : PrimeChart.Pol 0} (hq : q ≠ 0) {π : Ω → PolyRegion q}
    (hπ : IsCoveringMap π) : Nonempty (LoopKiller π) := by
  obtain ⟨x,hx⟩ := (PrimeChart.frequently_eval_ne hq 0).exists
  let S := {v : Vec 0 | MvPolynomial.eval v q ≠ 0}
  have hs : S = univ := eq_univ_of_forall fun z => Subsingleton.elim x z ▸ hx
  refine ⟨{ I := Fin 0, S := S, f := id, test := (Test.zero q).compl,
            lands := fun _ h => h, large := ?_, close := ?_ }⟩
  · change ¬ IsMeagre (id '' S)
    rw [image_id,hs]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  intro _ _ τ hc _
  have hr : Returns hπ (Path.Homotopic.Quotient.mk (Path.refl (π (τ 0)))) :=
    fun z => congrFun hπ.monodromy_refl z
  exact (returns_iff hπ _).mp hr τ hc (fun t => Subsingleton.elim _ _)

end
end ZilberPink.PathCover
