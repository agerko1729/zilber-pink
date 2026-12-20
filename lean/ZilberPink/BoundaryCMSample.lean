import ZilberPink.BoundaryCMFlip

/-!
# Dominant CM samples in one bounded affine chart at infinity
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)}

structure Sample (A : Set (Vec k)) (s : Finset (Fin k)) (j : Fin k) where
  u : Vec k
  mem : u ∈ simultaneous A
  σ : ℂ ≃+* ℂ
  m : ℕ
  bound : ∀ i, discIndex (u i) ≤ m
  principal : σ (jInvariant (u j)) = modulus m
  incident : j ∈ s
  nonzero : ∀ i ∈ s, jInvariant (u i) ≠ 0
  bounded : ∀ i, ‖σ (flip s (jInvariant ∘ u) i)‖ ≤ 1

theorem large_sample (h : (simultaneous A).Infinite) (n : ℕ) :
    ∃ (b : Finset (Fin k) × Fin k) (v : Sample A b.1 b.2), n ≤ v.m := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (large 1)
  have hn : ∃ u ∈ simultaneous A, ∃ i, max n N ≤ discIndex (u i) := by
    by_contra! hm
    exact h ((Set.Finite.pi' (fun _ : Fin k => finite_discIndex (max n N))).subset
      fun u hu i => ⟨hu.1 i,(hm u hu i).le⟩)
  obtain ⟨u,hu,i,hi⟩ := hn
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun l => discIndex (u l)) ⟨i,Finset.mem_univ _⟩
  let m := discIndex (u j)
  have hm : max n N ≤ m := hi.trans (hj i (Finset.mem_univ _))
  obtain ⟨σ,hσ⟩ := conjugate_dominant (hu.1 j)
  have he : σ (jInvariant (u j)) = modulus m := (map_jInvariant σ _).trans hσ
  let s := Finset.univ.filter fun i => 1 < ‖σ (jInvariant (u i))‖
  have hs (i) : i ∈ s ↔ 1 < ‖σ (jInvariant (u i))‖ := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
  have hsj : j ∈ s := (hs j).mpr (by rw [he]; exact hN m ((le_max_right ..).trans hm))
  refine ⟨(s,j),⟨u,hu,σ,m,fun i => hj _ (Finset.mem_univ i),he,hsj,?_,?_⟩,(le_max_left ..).trans hm⟩
  · intro i hi hz
    have ht := (hs i).mp hi
    norm_num [hz] at ht
  intro i
  by_cases hi : i ∈ s
  · simp only [flip,hi,if_true,comp_apply,map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ ((hs i).mp hi).le
  simp only [flip,hi,if_false,comp_apply]
  exact le_of_not_gt (mt (hs i).mpr hi)

theorem sample_sequence (h : (simultaneous A).Infinite) :
    ∃ (s : Finset (Fin k)) (j : Fin k) (v : ℕ → Sample A s j), Tendsto (fun n => (v n).m) atTop atTop := by
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b,hh⟩ := Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall (f:=(L : Filter ℕ)) (large_sample h))
  have ht (n : ℕ) : ∃ v : Sample A b.1 b.2, n ≤ v.m := by
    obtain ⟨t,ht,v,hv⟩ := (((eventually_ge_atTop n).filter_mono hl).and hh).exists
    exact ⟨v,ht.trans hv⟩
  choose v hv using ht
  exact ⟨b.1,b.2,v,tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun a ha => ha.trans (hv a)⟩

end
end ZilberPink.Legendre.RealCM.Boundary
