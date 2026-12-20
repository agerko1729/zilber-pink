import ZilberPink.LineJetFlags
import ZilberPink.DiskGaugeFinite

/-! A uniform truncation length suffices for all pairs of rational systems
in a fixed coefficient format. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Filter Matrix OrbitDescent OrbitDescent.Jet DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) {x : ℂ} {A B : FilteredLine.Data r}

theorem Flow.lower_entry_jet (F : Flow A x) (G : Flow B x) {M : Mat r} (hM : M.det ≠ 0)
    {i j : Fin r} (hij : a i < a j) {l n : ℕ} (hn : n < l)
    (h : LineMoves (F.flagTensor a j l) (G.flagTensor a j l) M) :
    iteratedDeriv n (fun t => connect F.U G.U M t i j) x = 0 := by
  let v := fun t => (F.reverse t).col j
  let w := fun t => M.mulVec (v t)
  have hv : AnalyticAt ℂ v 0 := analyticAt_pi_iff.mpr fun k => analytic_entry F.analytic_reverse k j
  have hw : AnalyticAt ℂ w 0 := analytic_action analyticAt_const hv
  have hd := analyticAt_pi_iff.mpr fun k => analytic_entry G.analytic i k
  have hm : truncate l w ∈ jetSpace l (G.flag a j) := by
    have he := (lineMoves_plucker_iff (F.independent_jets a j l) (G.independent_jets a j l) hM).mp h
    rw [range_jetMatrix (F.entries a j) (F.independent a j),range_jetMatrix (G.entries a j) (G.independent a j)] at he
    rw [← he]
    exact ⟨truncate l v,⟨v,hv,.of_forall (F.own a j),rfl⟩,(truncate_mulVec M hv l).symm⟩
  obtain ⟨u,hu,hk,ht⟩ := hm
  have hj : truncate (n+1) w = truncate (n+1) u := by
    funext p
    exact congrFun ht.symm (Fin.castLE hn p.1,p.2)
  have h₀ : (fun t => G.direct t i ⬝ᵥ u t) =ᶠ[𝓝 0] (fun _ => 0) :=
    ((G.annihilate a hij).and hk).mono fun t hz => hz.1 _ hz.2
  have hcomp : (fun t => connect F.U G.U M (x+t) i j) = (fun t => G.direct t i ⬝ᵥ w t) := by
    funext t
    rw [connect,mul_assoc]
    rfl
  have hd' := congrFun (iteratedDeriv_comp_const_add n (fun t => connect F.U G.U M t i j) x) 0
  rw [hcomp,add_zero,dot_derivative hd hw hu n hj,h₀.iteratedDeriv_eq n] at hd'
  simpa using hd'.symm

open DifferentialTests

theorem exists_length {P : Finset ℂ} (hx : x ∉ P) (e : Option (Fin r) → ℕ) (n : ℕ) :
    ∃ l : ℕ, 0 < l ∧ ∀ A B, Fits P e n A → Fits P e n B →
      ∀ (F : Flow A x) (G : Flow B x) (M : Mat r), M.det ≠ 0 →
      (∀ j, LineMoves (F.flagTensor a j l) (G.flagTensor a j l) M) →
      ∀ᶠ t in 𝓝 x, upper a (connect F.U G.U M t) := by
  let J := {k : Fin r × Fin r // a k.1 < a k.2}
  let f := fun (j : J) (y : Trajectory P r n e x) t => y.gauge true t j.val.1 j.val.2
  have hf (j : J) : Generated Trajectory.state x (f j) := Trajectory.mat true _ _
  obtain ⟨T,hT⟩ := (Trajectory.stable hx).finite_test hf
  refine ⟨T.sup Prod.snd + 1,Nat.zero_lt_succ _,?_⟩
  rintro A B ⟨c,hc⟩ ⟨d,hd⟩ F G M hM hm
  let y : Trajectory P r n e x :=
    { system := fun b => cond b A B
      c := fun b => cond b c d
      gauge := fun b => cond b (connect F.U G.U M) (connect G.U F.U M⁻¹)
      eval := by rintro (_|_);exact hd;exact hc
      equation := by
        rintro (_|_)
        · exact (G.equation.and F.equation).mono fun _ ht => ht.1.connects ht.2 _
        exact (F.equation.and G.equation).mono fun _ ht => ht.1.connects ht.2 _ }
  have hh := hT y fun k hk => F.lower_entry_jet a G hM k.1.property
    (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hk)) (hm k.1.val.2)
  filter_upwards [eventually_all.mpr hh] with t ht i j hij
  exact ht ⟨(i,j),hij⟩

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
