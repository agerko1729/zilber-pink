import ZilberPink.ACZLead

/-!
# The independence test in the descent through negative weights

At weight minus one the image under the logarithm
already has lower weight. At smaller weights a loss
of one filtration step still leaves disjoint spectra.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

variable (D : Chains N) {L : Mat r}
    (ht : ∀ p, MapsTo N.mulVec (step a L p) (step a L (p-1)))

private theorem filtration_mono {p q : ℤ} (h : p ≤ q) : stepSpace a L q ≤ stepSpace a L p := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,fun j hj => hu j (fun hp => hj (h.trans hp)),rfl⟩

include ht

theorem lower_sup {k p : ℤ} {u : Vec r} (hu : u ∈ stepSpace a L p ⊔ D.level k) :
    N.mulVec u ∈ stepSpace a L (p-1) ⊔ D.level (k-1) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  exact Submodule.mem_sup.mpr ⟨_,ht _ hx,_,D.level_mono (by omega) (D.lowers_level _ hy),(mulVec_add ..).symm⟩

theorem Relations.independent (h : Relations w a Q B N D.Y) (hl : Leading D a L B)
    {p k : ℤ} (hw : w = 2*p) (hk : k < 0) {u v : Vec r}
    (hu : u ∈ D.level 0) (hru : star u = u) (hfu : u ∈ stepSpace a L p ⊔ D.level k)
    (hn : N.mulVec u ∈ D.level k) (hrv : star v = v) (hv : v ∈ D.level k)
    (hf : v + Complex.I • N.mulVec u ∈ stepSpace a L p ⊔ D.level (k-1)) :
    v ∈ D.level (k-1) ∧ N.mulVec u ∈ D.level (k-1) := by
  have hrn : star (N.mulVec u) = N.mulVec u := by rw [star_action h.n.1,hru]
  obtain ⟨q,hq,hqp,hnq⟩ : ∃ q ≤ p, w+k < p+q ∧ N.mulVec u ∈ stepSpace a L q ⊔ D.level (k-1) := by
    by_cases he : k = -1
    · refine ⟨p,le_rfl,by omega,Submodule.mem_sup_right ?_⟩
      exact D.level_mono (by omega) (D.lowers_level _ hu)
    exact ⟨p-1,by omega,by omega,lower_sup D ht hfu⟩
  let U := stepSpace a L q ⊔ D.level (k-1)
  have hU : stepSpace a L p ⊔ D.level (k-1) ≤ U := sup_le_sup_right (filtration_mono hq) _
  have hv' : v ∈ U := by
    simpa using U.sub_mem (hU hf) (U.smul_mem Complex.I hnq)
  apply prev_pair D h.n.1 hrv hrn
  apply h.prev D hl ((D.level k).add_mem hv ((D.level k).smul_mem _ hn)) hf _ hqp
  rw [star_add,star_smul,hrv,hrn]
  exact U.add_mem hv' (U.smul_mem _ hnq)

end
end ZilberPink.Coordinates.SplitLimit
