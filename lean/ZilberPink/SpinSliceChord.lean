import ZilberPink.SpinSliceCone
import ZilberPink.SpinSliceDense

/-! An oblique line through two algebraic points meets a prescribed open of a divisor. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

variable (hp : p ≠ 0)

theorem exists_algebraic_chord {Y : Subvariety (obj p hp).X} (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hY : ¬ (Y : Set (obj p hp).X) ⊆ D)
    {E : (obj p hp).X → Set (obj p hp).X} (hE : ∀ x, IsClosed (E x)) (hn : ∀ x, E x ≠ univ) :
    ∃ q w : region p, (∀ i, IsAlgebraic ℚ (q.val i)) ∧ (∀ i, IsAlgebraic ℚ (w.val i)) ∧
      into p w ∉ E (into p q) ∧ ∃ t : ℂ, ∃ z ∈ (Y : Set (obj p hp).X) \ D, q.val + t • (w.val - q.val) = vec p z := by
  let A := obj p hp
  let k := (Order.height Y).toNat
  have hk : k+1 = d := by
    change (k:ℤ)+1 = d at hd
    omega
  obtain ⟨T,hT,h₀,h⟩ := A.M.generic_immersedPlot Y
  have he : ¬ (Y : Set A.X) ⊆ D ∪ T := fun he =>
    (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 D T hD hT he).elim hY h₀
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp he
  obtain ⟨B⟩ := h x hx (fun h => he (.inr h))
  let g : Vec k → Vec d := vec p ∘ B.g
  obtain ⟨hg,hi⟩ := immersed_vec (p:=p) B
  obtain ⟨q,hq,hnq⟩ := exists_algebraic_transverse hp (n:=k) (by omega) (g 0) (fderiv ℂ g 0)
  have hv : ∀ᶠ s in 𝓝 (0 : Vec k), B.g s ∈ (Y : Set A.X) \ D := by
    refine B.lands.and (B.plot.eventually_of_near (A.M.near_of_isOpen hD.isOpen_compl ?_))
    rw [B.center]
    exact fun h => he (.inl h)
  have hgood : ∀ᶠ w in 𝓝 (g 0), ∃ t : ℂ, ∃ z ∈ (Y : Set A.X) \ D, q.val + t • (w-q.val) = vec p z := by
    rw [←radial_open (g:=g) hk hg hi hnq,eventually_map]
    have hu : ∀ᶠ u : Vec k × ℂ in 𝓝 (0,1), u.1 ∈ {s | B.g s ∈ (Y : Set A.X) \ D} :=
      continuous_fst.continuousAt.eventually hv
    have ht : ∀ᶠ u : Vec k × ℂ in 𝓝 (0,1), u.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne one_ne_zero
    filter_upwards [hu,ht] with u hu ht
    refine ⟨u.2⁻¹,B.g u.1,hu,?_⟩
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht,one_smul,add_sub_cancel]
    rfl
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hgood
  obtain ⟨w,hw,hw',ha⟩ := exists_algebraic_off hp ho ⟨_,hu⟩ (hE (into p q)) (hn _)
  exact ⟨q,w,hq,ha,hw',hU hw⟩

end
end ZilberPink.Coordinates.AffinePrincipal
