import ZilberPink.SpinPinChain
import ZilberPink.SpinRotateBasis
import ZilberPink.SpinInner

/-! Traces at fixed lines force the projective differences to arise from one change of frame. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Pin.Patch

private theorem square_nhds {L : Set (Mat 3)} (hL : L ∈ 𝓝 (1:Mat 3)) :
    ∃ V ∈ 𝓝 (1:Mat 3), V ⊆ L ∧ ∀ M ∈ V, ∀ N ∈ V, M*N ∈ L := by
  have ht : Tendsto (fun t : Mat 3 × Mat 3 => t.1 * t.2) (𝓝 (1,1)) (𝓝 1) := by
    have hh : Continuous (fun t : Mat 3 × Mat 3 => t.1 * t.2) := continuous_fst.mul continuous_snd
    simpa using hh.tendsto (1,1)
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp (ht.eventually hL)
  exact ⟨L ∩ (U ∩ V),inter_mem hL (inter_mem hu hv),inter_subset_left,
    fun M hM N hN => he (a:=(M,N)) ⟨hM.2.1,hN.2.2⟩⟩

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3}
    {D : ℂ → Mat 3} (P : Patch Q v D x)
include P

theorem inner (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x)
    (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0) :
    ∃ E : Mat 3, Neutral Q v (fun t => D t - E) x := by
  obtain ⟨U,hU,hu,hmul⟩ := square_nhds P.near_one
  obtain ⟨V,hV,hv',hmul'⟩ := square_nhds hU
  obtain ⟨b,W,hW,hb,hspan,hfix⟩ := rotation_basis hB hs hv P.nonzero hp hm he P.near_x hV
  have hf (i j k) := hfix 1 (by intro v u;change pairing Q ((1:Mat 3).mulVec v) ((1:Mat 3).mulVec u) = _;simp)
    (mem_of_mem_nhds hW) i j k
  have ha (i) := (hb i).1
  have ht (i) : (b i).l ∈ U := hv' (hb i).2
  have hpair (i j) : (b i*b j).l ∈ U := hmul' _ (hb i).2 _ (hb j).2
  have hprod (i j) := P.product (ha i) (ha j) (hu (ht i)) (hu (ht j)) (hu (hpair i j))
  have h₂ (i j) : (P.slope (b i) * (b j).l + (b i).l * P.slope (b j)).trace = 0 := by
    rw [←hprod i j]
    exact P.trace_fixed ((ha i).mul (ha j)) (hu (hpair i j)) (hf i j j).2.1
  have h₃ (i j k) : (P.slope (b i) * (b j).l * (b k).l + (b i).l * P.slope (b j) * (b k).l +
      (b i).l * (b j).l * P.slope (b k)).trace = 0 := by
    have hh : (b i*b j*b k).l ∈ P.L := hmul _ (hpair i j) _ (ht k)
    have h := P.trace_fixed (((ha i).mul (ha j)).mul (ha k)) hh (hf i j k).2.2
    rw [P.product ((ha i).mul (ha j)) (ha k) (hu (hpair i j)) (hu (ht k)) hh,hprod i j,add_mul] at h
    exact h
  obtain ⟨E,hE⟩ := exists_inner (fun i => (b i).l) (fun i => P.slope (b i)) hspan h₂ h₃
  refine ⟨E,P.U,P.near_x,U ∩ W,inter_mem hU hW,?_⟩
  rintro R hR ⟨hu',hw⟩ t ht' s hs' hts
  apply neutral_of_clean
  rw [P.value R hR (hu hu') t ht' s hs' hts]
  apply hE R.l (P.slope R)
  intro i
  have h : (b i * R).l ∈ P.L := hmul _ (ht i) _ hu'
  rw [←P.product (ha i) hR (hu (ht i)) (hu hu') h]
  exact P.trace_fixed ((ha i).mul hR) h (hfix R hR hw i i i).1

end Pin.Patch

end
end ZilberPink.Fuchsian.SpinSquare
