import ZilberPink.PacketCurveRescale
import ZilberPink.PacketCurveIntegral

/-!
# Finitely many equations sufficing for transitivity on a curve
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

structure Presentation (E : CoeffField) (V : ℂ → Set (Vec n)) where
  F : Fin n → Polynomial (Polynomial E)
  pos : ∀ i, 0 < (F i).natDegree
  roots : ∀ z, ∀ x ∈ V z, solves F z x
  tests : ∀ b : ℕ, ∃ G : Polynomial (Polynomial E), CycloSpecialization.Cover G ∧
    ∀ z, ∀ x ∈ V z, (atValue G z).eval (test (scaled F z x) b) = 0

theorem Presentation.exists_equations (P : Presentation E V) :
    ∃ U : Finset (Polynomial (Polynomial E)), (∀ F ∈ U, CycloSpecialization.Cover F) ∧
    ∀ {m N S}, ConjugateSet E m N S → avoidBound P.F ≤ N →
      (∀ t ∈ S, ∀ F ∈ U, Transitive E t (atValue F t)) →
      ∀ z ∈ S, ∀ t ∈ S, ∀ x ∈ V z, ∀ y ∈ V t, Related E z x t y := by
  classical
  choose G hG h using P.tests
  let U := (Finset.range (degreeBound (normalize P.F)*n+1)).image G
  refine ⟨U,?_,fun hS hN ht z hz t ht' x hx y hy => ?_⟩
  · rintro F hF
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hF
    exact hG b
  apply related_unscale hS ht' P.pos hN
  refine related_of_tests hS hz ht' (fun i => ((monic_normalize P.pos i).map _).ne_zero)
    (solves_scaled P.pos (P.roots z x hx)) (fun b hb => ?_)
  have hb' : G b ∈ U := Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr (Nat.lt_succ_of_le hb),rfl⟩
  exact ⟨G b,ht t ht' (G b) hb',h b z x hx,h b t y hy⟩

def branch (U : Set ℂ) (ψ : ℂ → Vec n) (z : ℂ) : Set (Vec n) := {x | z ∈ U ∧ x = ψ z}

theorem presentation_branch {U : Set ℂ} {ψ : ℂ → Vec n}
    (ho : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
    (ha : ∀ i, AnalyticOnNhd ℂ (fun t => ψ t i) U)
    (h : ∀ i, ∃ F : Polynomial (Polynomial E), 0 < F.natDegree ∧ relation U (fun t => ψ t i) F) :
    Nonempty (Presentation E (branch U ψ)) := by
  choose F hd he using h
  let v := fun z => scaled F z (ψ z)
  have hs : ∀ z ∈ U, solves F z (ψ z) := fun z hz i => he i z hz
  have ha' (i) : AnalyticOnNhd ℂ (fun t => v t i) U := by
    intro z hz
    refine AnalyticAt.mul ?_ (ha i z hz)
    change AnalyticAt ℂ (fun t => (view (F i).leadingCoeff).eval t) z
    simp only [eval_eq_sum_range]
    exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)
  have he' (i) : ∃ G : Polynomial (Polynomial E), G.Monic ∧ relation U (fun t => v t i) G :=
    ⟨normalize F i,monic_normalize hd i,fun z hz => solves_scaled hd (hs z hz) i⟩
  refine ⟨⟨F,hd,fun z x hx => hx.2.symm ▸ hs z hx.1,fun b => ?_⟩⟩
  obtain ⟨G,hg,hg'⟩ := exists_test_cover ho hc hne ha' he' b
  exact ⟨G,hg,fun z x hx => hx.2.symm ▸ hg' z hx.1⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
