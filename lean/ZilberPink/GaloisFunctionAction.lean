import ZilberPink.GaloisFunctionTransport

/-! The profinite action commutes with rational functions fixed by the automorphism. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) {x : punctured P} {y : punctured Q}

theorem natural (σ : baseAut x) (τ : baseAut (F.map x)) (he : σ.val = τ.val)
    (hF : F.Fixed σ.val) (a : Completed x) :
    F.completed x (profiniteAction x σ a) = profiniteAction (F.map x) τ (F.completed x a) := by
  obtain ⟨σ,hσ⟩ := σ
  obtain ⟨τ,hτ⟩ := τ
  change σ = τ at he
  subst τ
  apply Substitution.Matches.unique (enough Q) _ (matches_profiniteAction _ _ _)
  intro n M K h u
  obtain ⟨N,hM,hK⟩ := ((F.eventually_fits M).and (F.eventually_fits K)).exists
  obtain ⟨v,rfl⟩ := (F.layer hM x).surjective u
  have hh := matches_profiniteAction x ⟨σ,hσ⟩ a n _ _ (F.conjugate hM hK h hσ.2 hF) v
  have hi := congrArg (F.layer hK x) hh
  rw [F.layer_lift hM hK h hσ.2 hF hσ.1 hτ.1,F.layer_turn,F.layer_turn,
    F.layer_lift hM hK h hσ.2 hF hσ.1 hτ.1] at hi
  exact hi

def loopsTo (he : F.map x = y) : Loops x →* Loops y := FundamentalGroup.mapOfEq F.map he
def completedTo (he : F.map x = y) : Completed x →* Completed y := Trace.completedMap (F.loopsTo he)

theorem loopsTo_rfl (x : punctured P) : F.loopsTo (x:=x) rfl = F.loops x := by
  apply MonoidHom.ext
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  rw [←hγ,loopsTo,FundamentalGroup.mapOfEq_apply]
  rfl

theorem naturalTo (he : F.map x = y) (σ : baseAut x) (τ : baseAut y) (ht : σ.val = τ.val)
    (hF : F.Fixed σ.val) (a : Completed x) :
    F.completedTo he (profiniteAction x σ a) = profiniteAction y τ (F.completedTo he a) := by
  subst y
  rw [completedTo,loopsTo_rfl]
  exact F.natural σ τ ht hF a

theorem galois_natural (he : F.map x = y) (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val)
    (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) (hy : IsAlgebraic ℚ y.val)
    (g : galoisGroup x) (k : galoisGroup y) (hk : g.val = k.val)
    (σ : baseAut x) (τ : baseAut y) (ht : σ.val = τ.val) (hg : Extends σ.val g.val)
    (hF : F.Fixed σ.val) (a : Completed x) :
    F.completedTo he (galoisAction hp hx g a) = galoisAction hq hy k (F.completedTo he a) := by
  rw [galoisAction_eq hp hx g σ hg,galoisAction_eq hq hy k τ (by rwa [←ht,←hk])]
  exact F.naturalTo he σ τ ht hF a

end PlaneFunction

end
end ZilberPink.RiemannCover
