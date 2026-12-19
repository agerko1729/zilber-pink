import ZilberPink.GramRadiusBoundary
import ZilberPink.GramRadiusTransport
import ZilberPink.GramRadiusGate

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover CauchyGate
variable {P : Finset ℂ} {w w' : punctured P} {A B : Disk}

/-- The compact Dirichlet region may meet the edges of the two
smaller disks but its interior must miss both. -/
theorem boundary_transport (ha : A.region ⊆ punctured P) (hw : A.center = w.val)
    (hb : B.region ⊆ punctured P) (hw' : B.center = w'.val) :
    ∃ L L' : ℝ, 0 ≤ L ∧ 0 ≤ L' ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (r : ℕ) (ρ : G →* Equiv.Perm (Fin r))
        (H : FlatMetric (flat D) (rep ρ)), IntegrableOn H.baseDensity (flat D).base →
        ∀ (x : M.layer w) (y : M.layer w') (X Y : Frame (Fin r)),
        H.value x.val = metric X → H.value y.val = metric Y →
        ∀ (j k : ℕ) (c b : ℝ), 0 ≤ c → Control H A j c → Control H B k b →
        ∀ V : Set ℂ, IsCompact V → V ⊆ punctured P → volume (frontier V) = 0 →
        (shrink A j).region ⊆ (interior V)ᶜ → (shrink B k).region ⊆ (interior V)ᶜ →
        ∀ (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h) (u v : M.Ω) (d l : ℕ) (s t : ℂ),
          let E := boundaryCost H V
          let a := cost M.S.degree j r L E c + centerCost j k r L' E c b
          let T := F.cauchyTransport ρ u v d l
          let U := circle F ρ u v d l s t
          leak T (copies d X) (copies d Y) ≤ logVol T + d*a ∧
            leak U (copies d X) (copies l Y) ≤ logVol U + (max d l:ℕ)*a := by
  obtain ⟨L,K,hL,hK,H⟩ := transport_bound ha hw hb hw'
  refine ⟨L,K,hL,hK,fun n M _ G _ _ D r ρ N hi x y X Y hx hy j k c b hc hu hv V hV hs hn hA hB h F u v d l s t => ?_⟩
  let a := fun E => cost M.S.degree j r L E c + centerCost j k r K E c b
  let T := F.cauchyTransport ρ u v d l
  let U := circle F ρ u v d l s t
  let S := {E | leak T (copies d X) (copies d Y) ≤ logVol T + d*a E ∧
    leak U (copies d X) (copies l Y) ≤ logVol U + (max d l:ℕ)*a E}
  have h₀ : Continuous a := by unfold a cost centerCost;fun_prop
  have hS : IsClosed S := (isClosed_le continuous_const (continuous_const.add (continuous_const.mul h₀))).inter
    (isClosed_le continuous_const (continuous_const.add (continuous_const.mul h₀)))
  refine boundary_mem N hi hV hs hn hS fun R hR he => ?_
  have hx' : (flat D).z x.val = A.center := (congrArg Subtype.val x.property).trans hw.symm
  have hy' : (flat D).z y.val = B.center := (congrArg Subtype.val y.property).trans hw'.symm
  exact H n M G D r ρ R hR x y X Y
    ((he _ (hx'.symm ▸ hA (center_mem A j))).trans hx) ((he _ (hy'.symm ▸ hB (center_mem B k))).trans hy)
    j k c b hc (control_agrees N hu hA he) (control_agrees N hv hB he) h F u v d l s t

theorem boundary_gate (ha : A.region ⊆ punctured P) (hw : A.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H A j c →
        ∀ V : Set ℂ, IsCompact V → V ⊆ punctured P → volume (frontier V) = 0 →
        (shrink A j).region ⊆ (interior V)ᶜ →
        ∀ s t : List (Step M (Fin r)), (∀ i ∈ s, i.ideal ∈ range ρ) → (∀ i ∈ t, i.ideal ∈ range ρ) → ∀ d l,
          let U := gate (product F ρ d l s) (product F ρ d l t)
          let Z := double (copies d X)
          leak U⁻¹ Z Z = leak U Z Z ∧
            |leak U Z Z - logVol U| ≤ 2*d*cost M.S.degree j r L (boundaryCost H V) c := by
  obtain ⟨L,hL,H⟩ := gate_bound ha hw
  refine ⟨L,hL,fun n M _ G _ _ D h F r ρ N hi x X hx j c hc hu V hV hv hn hA s t hs ht d l => ?_⟩
  let U := gate (product F ρ d l s) (product F ρ d l t)
  let Z := double (copies d X)
  let S := {E | |leak U Z Z-logVol U| ≤ 2*d*cost M.S.degree j r L E c}
  have hS : IsClosed S := isClosed_le continuous_const (by unfold cost;fun_prop)
  refine ⟨leak_inv _ _ (det_gate ..),boundary_mem N hi hV hv hn hS fun R hR he => ?_⟩
  have hx' : (flat D).z x.val = A.center := (congrArg Subtype.val x.property).trans hw.symm
  exact (H n M G D h F r ρ R hR x X ((he _ (hx'.symm ▸ hA (center_mem A j))).trans hx)
    j c hc (control_agrees N hu hA he) s t hs ht d l).2

end
end ZilberPink.GramRadius
