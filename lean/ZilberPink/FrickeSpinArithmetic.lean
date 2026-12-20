import ZilberPink.FrickeSpinMonodromy
import ZilberPink.FrickeSpinWords
import ZilberPink.ConjugateBelyiTests

/-!
# Arithmeticity of every rank-three variation on the thrice-punctured sphere
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates AffineLine PathCover ConjugateReturn MeridianLimit FrickeSpin
open Infinitesimal RiemannCover.Inertia PlaneVariation Set
open scoped Matrix.Norms.Frobenius
noncomputable section

local notation "P" => Fricke.points

theorem ArithmeticConnection.three_point_rank_three (V : Variation (model P) 3) : ArithmeticConnection V := by
  let x : punctured P := ⟨-1,by simp [punctured,Fricke.points];norm_num⟩
  have hx : IsAlgebraic ℚ x.val := isAlgebraic_one.neg
  obtain ⟨A,C,_,ha,_⟩ := V.exists_regular_realization
  obtain ⟨T,ht,hu⟩ := orthogonal_conjugate x C algebraic_zero_one ha hx
  obtain ⟨a,b,h₁,h₂,h₃,hgen⟩ := Fricke.generators x
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  apply (iff_algebraic_short algebraic_zero_one C ha hs hx).mpr
  intro γ _ σ
  let ρ := conjugateRep x C σ algebraic_zero_one ha
  let τ := (reframe T ht).comp ρ
  have he (g) : (τ g).trace = (ρ g).trace := trace_change ht _
  have hl (g) : Lift (τ g) := lift_of_orthogonal (hu σ g)
  have hm (q : Pole P) {g : FundamentalGroup (punctured P) x} (hg : Meridian (Physical.place q) g) :
      IsAlgebraic ℚ (τ g).trace := by
    rw [he,show (ρ g).trace = _ from trace_invariant.conjugate x C σ algebraic_zero_one ha hx hg]
    exact ordinary_algebraic x g
  let g := FundamentalGroup.fromPath (.mk γ)
  have hh := algebraic_words τ (hl a) (hl b)
    (hm (some ⟨1,by simp [Fricke.points]⟩) h₁)
    (hm (some ⟨0,by simp [Fricke.points]⟩) h₂) (hm none h₃) (g:=g) (by rw [hgen];trivial)
  rw [he] at hh
  unfold ρ g at hh
  rw [conjugateRep,returnRep_trace,returnRep_loop] at hh
  exact hh

theorem ArithmeticConnection.three_point_le_three {r : ℕ} (V : Variation (model P) r) (hr : r ≤ 3) :
    ArithmeticConnection V := by
  by_cases h : r = 3
  · subst r;exact .three_point_rank_three V
  exact .of_rank_le_two algebraic_zero_one V (by omega)

theorem FilteredLine.three_point_le_three {r : ℕ} {V : Variation (model P) r} {x : Space P}
    (D : V.MonodromySplit (smooth P) x) (hr : r ≤ 3) :
    ∃ U, Presents D D.moving.variation.label U ∧ Defined P U :=
  (ArithmeticConnection.three_point_le_three V hr).presentation algebraic_zero_one D

theorem exists_threePointConnection_tests_higher (x : Space P) :
    ∃ L : ∀ r, Finset (Variation (model P) r),
      (∀ r V, V ∈ L r → 4 ≤ r ∧ V.weight = 0 ∧
        V.FullMonodromyLie (smooth P) x ∧ V.data.p (whole (Space P)) = 1) ∧
      (ThreePointConnections ↔ ∀ r V, V ∈ L r → ArithmeticConnection V) := by
  classical
  obtain ⟨L,hL,he⟩ := exists_threePointConnection_tests x
  refine ⟨fun r => (L r).filter (fun _ => 4 ≤ r),?_,?_,?_⟩
  · intro r V hv
    obtain ⟨h,hr⟩ := Finset.mem_filter.mp hv
    exact ⟨hr,(hL r V h).2⟩
  · exact fun h r V hv => he.mp h r V (Finset.mem_filter.mp hv).1
  intro h
  refine he.mpr fun r V hv => ?_
  by_cases hr : 4 ≤ r
  · exact h r V (Finset.mem_filter.mpr ⟨hv,hr⟩)
  exact .three_point_le_three V (by omega)

end
end ZilberPink.Fuchsian
