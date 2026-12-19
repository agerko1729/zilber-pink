import ZilberPink.BranchThreshold
import ZilberPink.LiftBranchGeneric
import ZilberPink.AABGeneric
import ZilberPink.AdherenceChart

/-!
# Jacobian thresholds along generic punctured parameters

An order need not be bounded in advance. A threshold that holds
on the generic ultrafilter propagates along any connected
punctured neighborhood on which it has analytic equations.
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section


open DomainQuotient.BranchMap

variable {n : ℕ} {F : Ultrafilter (Vec n)}

def Extends (P : Vec n → Prop) : Prop :=
  ∃ S : Set (Vec n), ConstructibleAt S 0 ∧ ∀ᶠ y in 𝓝[toric n] 0, y ∈ S ↔ P y

theorem Extends.generic_iff {P : Vec n → Prop} (h : Extends P) (hF : (F : Filter (Vec n)) ≤ generic 0) :
    (∀ᶠ y in (F : Filter (Vec n)), P y) ↔ (∀ᶠ y in generic 0, P y) := by
  refine ⟨fun hh => ?_,fun h => h.filter_mono hF⟩
  obtain ⟨S,hS,he⟩ := h
  have hu := he.filter_mono generic_le_toric
  rcases hS.generic_dichotomy with h|h
  · exact (hu.and h).mono fun _ hv => hv.1.mp hv.2
  obtain ⟨_,h,hu,hp⟩ := (hh.and ((hu.and h).filter_mono hF)).exists
  exact (hp (hu.mpr h)).elim

theorem punctured_preconnected {T : Set (Vec n)} (h : T ∈ 𝓝[toric n] 0) :
    ∃ U ∈ 𝓝[toric n] 0, IsPreconnected U ∧ U ⊆ T := by
  have ho : IsOpen (toric n) := by
    unfold toric
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  obtain ⟨B,hB,hs,hc⟩ := PathCover.generic_path_ball ho generic_all (eventually_nhdsWithin_iff.mp h)
  exact ⟨B ∩ toric n,inter_mem (nhdsWithin_le_nhds hB) self_mem_nhdsWithin,hc.isConnected.isPreconnected,
    fun _ h => hs h.1 h.2⟩

theorem order_at_generic (hF : (F : Filter (Vec n)) ≤ generic 0) (b : Vec n → ℕ) (P : ℕ → Vec n → Prop)
    (he : ∀ c j, Extends (fun y => threshold c (b y) (P j y)))
    (hz : ∀ᶠ y in 𝓝[toric n] 0, ∀ c j, ZerosAt {t | threshold c (b t) (P j t)} y)
    (hf : ∀ᶠ y in 𝓝[toric n] 0, P 0 y ∧ ∃ j, ¬ P j y) :
    ∃ m, ∀ᶠ t in (F : Filter (Vec n)), P m t ∧ ¬ P (m+1) t ∧ ∀ᶠ v in 𝓝 t, P m v := by
  classical
  obtain ⟨U,hU,hc,h⟩ := punctured_preconnected (hz.and hf)
  let T := fun c j => {t | threshold c (b t) (P j t)}
  have hu : ∀ᶠ y in generic 0, y ∈ U := generic_le_toric hU
  have hsub (c j) (ht : T c j ∈ generic 0) : U ⊆ T c j := by
    obtain ⟨y,hy,ht⟩ := (hu.and (eventually_nhds_of_generic ht)).exists
    exact (AttachedChart.propagate hc (fun t ht => (h ht).1 c j) hy ht).trans interior_subset
  have hb : ∃ c, ∃ y ∈ U, b y = c := by obtain ⟨y,hy⟩ := hu.exists; exact ⟨b y,y,hy,rfl⟩
  let c := Nat.find hb
  obtain ⟨y,hy,hy'⟩ := Nat.find_spec hb
  have h₀ : T c 0 ∈ generic 0 := hu.mono fun t ht => Or.inr ⟨Nat.find_min' hb ⟨t,ht,rfl⟩,(h ht).2.1⟩
  have hn : ∃ j, T c j ∉ generic 0 := by
    obtain ⟨j,hj⟩ := (h hy).2.2
    refine ⟨j,fun ht => ?_⟩
    rcases hsub c j ht hy with hi|hi
    · omega
    exact hj hi.2
  let m := Nat.find hn - 1
  have hm : m+1 = Nat.find hn := by
    have hh : Nat.find hn ≠ 0 := fun he => (Nat.find_spec hn) (he.symm ▸ h₀)
    omega
  have hyes : T c m ∈ generic 0 := not_not.mp (Nat.find_min hn (show m < _ by omega))
  have hno : T c (m+1) ∉ generic 0 := by rw [hm];exact Nat.find_spec hn
  have hh : ∀ᶠ y in generic 0, y ∉ T c (m+1) := by
    obtain ⟨S,hS,h'⟩ := he c (m+1)
    have hv := h'.filter_mono generic_le_toric
    rcases hS.generic_dichotomy with h|h
    · exact (hno ((hv.and h).mono fun _ hp => hp.1.mp hp.2)).elim
    exact (hv.and h).mono fun _ hp => mt hp.1.mpr hp.2
  have hp : ∀ᶠ y in generic 0, P m y ∧ ¬ P (m+1) y := by
    filter_upwards [hyes,hh] with t hy hn
    have hi := hy.resolve_left fun h => hn (.inl h)
    exact ⟨hi.2,fun h => hn (.inr ⟨hi.1,h⟩)⟩
  exact ⟨m,((hp.and (eventually_nhds_of_generic (hp.mono fun _ h => h.1))).mono
    fun _ h => ⟨h.1.1,h.1.2,h.2⟩).filter_mono hF⟩


end
end ZilberPink.ComplexGerms.Resolution
