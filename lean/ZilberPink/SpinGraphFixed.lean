import ZilberPink.SpinGraphTransfer
import ZilberPink.SmoothPeriod
import ZilberPink.PeriodZero

/-!
# A stationary highest ray forces stationary Hodge flags
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology

theorem SplitForm.step_eq {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B C : Mat 3}
    {e : RationalChange 3} (h : SplitForm (e.pushPairing Q))
    (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C) (hs : Shape a)
    {τ : ℂ} (ht : 0 < τ.im) (hb : axis τ ∈ piece a (e.l*B) 1) (hc : axis τ ∈ piece a (e.l*C) 1)
    (p : ℤ) : step a B p = step a C p := by
  have he (z : ℂ) (hz : z ≠ 0) : torusOperator 0 a B z = torusOperator 0 a C z :=
    ((embedding e).induced_eq (h.intertwines hB hs ht hb hz)).symm.trans
      ((embedding e).induced_eq (h.intertwines hC hs ht hc hz))
  have hh (q : ℤ) : piece a B q = piece a C q := by
    ext v
    rw [weightZero_piece_iff hB.basis,weightZero_piece_iff hC.basis]
    exact forall_congr' fun z => forall_congr' fun hz => by rw [he z hz]
  have hi (S : Set (Vec 3)) : (1 : RationalChange 3).l.mulVec '' S = S := by
    rw [RationalChange.one_l,show (1 : Mat 3).mulVec = id from funext one_mulVec,image_id]
  exact (hi _).symm.trans ((1 : RationalChange 3).step_image hB.basis hC.basis (fun q => (hi _).trans (hh q)) p)

variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem not_fixed {i : Space P} (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    {e : RationalChange 3} (he : SplitForm (e.pushPairing (V.Q i))) {τ : ℂ} (ht : 0 < τ.im) :
    ¬ (model P).Near i (fun u => axis τ ∈ piece V.label (e.l * V.H i u) 1) := by
  intro h
  apply hp.not_ge
  apply (V.periodBoundGerm_iff_smooth (smooth P) (Y:=whole (Space P)) (x:=i) (mem_univ _) 0).mp
  have hn := (V.openPatch _ _ (V.covers i)).and h
  refine hn.near.mono fun y hy _ => ?_
  obtain ⟨L⟩ := (smooth P).2.exists_local_plot y
  have hh := L.plot.eventually_of_near (L.center.symm ▸ hy)
  obtain ⟨B,hB⟩ := V.transversality i _ L.g L.plot (hh.mono fun _ hu => hu.1)
  apply (V.periodBoundAt_iff_local_rank (Y:=whole (Space P)) L hy.self.1 hB).mpr
  have hf : ∀ᶠ t in 𝓝 0, ∀ p, step V.label (B t) p = step V.label (B 0) p := by
    filter_upwards [hh,hB.flags] with t hu hv p
    have hb := V.polarized _ _ hu.1
    have hc := V.polarized _ _ hh.self_of_nhds.1
    rw [hw] at hb hc
    exact (hv.2 p).trans ((he.step_eq hb hc hs ht hu.2 hh.self_of_nhds.2 p).trans
      (hB.flags.self_of_nhds.2 p).symm)
  have hz := hB.flags.self_of_nhds.1
  have hr : flagRank V.label B = 0 :=
    (flagRank_eq_zero_iff hz).mpr (eq_univ_of_forall (tangent_of_fixed_flag _ _ hB.analytic hz hf))
  rw [hr,Nat.cast_zero]

end
end ZilberPink.Fuchsian.SpinSquare
