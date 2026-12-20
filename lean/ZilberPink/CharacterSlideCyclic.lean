import ZilberPink.ScalarOrbitInteger

/-! An infinite integral character orbit is detected by a single cyclic action on a single short word. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ : Type} [Group G] [Group Γ] (α : Γ →* MulAut G)
    (χ : G → ℤ) {S : Set G}

def CyclicValues {K : Type} (f : G → K) (b : Γ) (w : G) : Set K :=
  range fun k : ℕ => f (α (b^k) w)

theorem finite_iff_cyclic (ρ : G →* Matrix (Fin r) (Fin r) ℤ) (he : ∀ w, (ρ w).trace = χ w)
    (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    (traceOrbit α χ).Finite ↔ ∀ b w, w ∈ Energy.tests S (2*r^2) → (CyclicValues α χ b w).Finite := by
  constructor
  · intro h b w _
    refine (h.image (fun f => f w)).subset ?_
    rintro _ ⟨k,rfl⟩
    exact ⟨_,mem_range_self (b^k),rfl⟩
  intro h
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let τ := (Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom.comp ρ
  have hu : traceFn τ = (Int.castRingHom ℤ_[2]) ∘ χ := by
    funext w
    change ((ρ w).map (Int.castRingHom ℤ_[2])).trace = (χ w:ℤ_[2])
    rw [←AddMonoidHom.map_trace,he]
    rfl
  apply (map_orbit α (Int.castRingHom ℤ_[2]) Int.cast_injective χ).1.mp
  rw [←hu]
  by_contra hn
  have hc (b : Γ) : Continuous (α b) := continuous_of_discreteTopology
  have ht : Continuous (traceFn τ) := continuous_of_discreteTopology
  obtain ⟨w,hw,b,hb,n,hn⟩ := exists_moving_word α hc τ ht
    (MonoidHom.id G) (show DenseRange (MonoidHom.id G) from surjective_id.denseRange) hg hs hn
  let T := (Int.castRingHom ℤ_[2]) '' CyclicValues α χ b w
  have hT : T.Finite := (h b w hw).image _
  have hv (x : ℤ_[2]) : ∀ᶠ k in atTop, red k x = red k (traceFn τ w) → x = traceFn τ w := by
    by_cases ha : x = traceFn τ w
    · exact Eventually.of_forall fun _ _ => ha
    filter_upwards [eventually_gt_atTop (x - traceFn τ w).valuation] with k hk he
    exact (hk.not_ge ((precision_iff ha k).mp he)).elim
  obtain ⟨k,hk,he⟩ := (((eventually_all_finite hT).mpr fun x _ => hv x).and (eventually_ge_atTop n)).exists
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  have hp := powers α hc τ ht hb hn d
  have hw' : traceFn τ (α (b^(2^d)) w) ∈ T := by
    rw [hu]
    exact ⟨_,mem_range_self (2^d),rfl⟩
  exact hp.2 (congrArg (red _) (hk _ hw' (hp.1 w)))

end
end ZilberPink.ScalarOrbit
