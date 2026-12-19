import ZilberPink.ACFObstruction
import ZilberPink.ACFRaise
import ZilberPink.ACFWidths

/-!
# Constructing the two incompatible tests

A failure of stability produces the finite subgroups
and the quotient row for any fixed marker exponent
and any fixed lower width requirement.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

private theorem exposed_row {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q)) :
    ∃ l g f, ¬ A.Stable (F.space J) →
      LastDepth A F J l ∧ height f ≤ F.weight ∧
      (∀ h, (thick (F.space J) h).map (test f) ≤ multiples R h) ∧
      ∀ s h, l+s ≤ h → (moved A g (band (F.space J) (l+s) h)).map (test f) = multiples R (h-s) := by
  by_cases hn : A.Stable (F.space J)
  · exact ⟨0,1,0,fun hc => (hc hn).elim⟩
  obtain ⟨l,hl⟩ := exists_lastDepth A F J hn
  obtain ⟨g,i,hi,he⟩ := hl.exposed
  refine ⟨l,g,F.cov i,fun _ => ⟨hl,F.cov_bound _,?_,he⟩⟩
  rintro h _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv⟩ := (mem_thick F J).mp hx i hi
  exact ⟨v,hv.symm⟩

open Filter

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

variable {I u A F J} {m : ℕ → ℕ} {Δ : Subgroups q}

theorem obstruction_of_failure (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i) ∧ 2^(m i) ≤ 2*u i)
    (hF : Subpower I (fun i => (F i).weight) u)
    (hd : ∀ᶠ i in (I : Filter ℕ), Δ i ≤ thick ((F i).space (J i)) (m i) ∧ (A i).Stable (Δ i))
    (hl : LongCharacters I u m F J Δ)
    (hne : ¬ ∀ᶠ i in (I : Filter ℕ), (A i).Stable ((F i).space (J i))) (t M : ℕ) :
    Nonempty (Obstruction I u A F J t M) := by
  choose l g f hf using fun i => exposed_row (A i) (F i) (J i)
  have hx := (Ultrafilter.eventually_not.mpr hne).mono fun i hi => hf i hi
  have hlast := hx.mono fun _ hh => hh.1
  let n := fun i => max (m i) (l i)
  have hun : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(n i) :=
    hm.mono fun _ hi => hi.1.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  obtain ⟨b,_,hb⟩ := hl
  obtain ⟨s,h,N,hN,hs,hw,hb'⟩ := choose_widths hu hun q t (b+2) M
  have hn (i) : n i ≤ h i := (Nat.le_add_right _ _).trans (hb' i).1
  have hls (i) : l i+s i ≤ h i := (Nat.add_le_add_right (le_max_right _ _) _).trans (hb' i).1
  let E := fun i => (F i).space (J i)
  let P := fun i => raised (E i) (Δ i) (m i) (l i)
  let D := fun i => band (P i) (n i) (h i)
  let T := fun i => band (E i) (l i+s i) (h i)
  have hsmall := subpower_of_polynomial hF hN (hw.mono fun _ hi => hi.1)
  have hd' : ∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ D i ∧
      D i ≤ thick (E i) (h i) ∧ (A i).Stable (D i) := by
    filter_upwards [hd,hlast] with i hdi hli
    obtain ⟨ha,hc⟩ := raised_stable (A i) (F i) (J i) hli.stable hdi.2 hdi.1
    exact ⟨le_sup_right,band_le_of_le _ (hn i) hc,stable_band _ _ ha⟩
  refine ⟨⟨s,h,l,N,D,T,g,f,hs,hw,hsmall,subpower_of_le hsmall (hx.mono fun _ hi => hi.2.1),
    hlast,fun i => ⟨hls i,rfl⟩,hd',?_,?_⟩⟩
  · filter_upwards [hu.eventually (eventually_ge_atTop 2),hm,hb] with i hui hmi hbi v hv
    have hv' := (character_band_iff (F i) (J i) (P i) (hn i) v).mp hv
    have hc := raised_long (F i) (J i) hui hmi.2 hbi v hv'
    exact lt_of_not_ge fun he => hc.not_ge ((Nat.pow_le_pow_left he (b+2)).trans (hb' i).2)
  filter_upwards [hd',hx] with i hi hxi
  exact ⟨(Submodule.map_mono hi.2.1).trans (hxi.2.2.1 _),hxi.2.2.2 _ _ (hls i)⟩

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
