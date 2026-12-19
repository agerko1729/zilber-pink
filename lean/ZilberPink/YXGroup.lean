import ZilberPink.YXSheet
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Generating the deck group using two open sections

The argument uses the preconnectedness of the cover
and the freeness of the action at each point.
-/

namespace ZilberPink.Energy.Hermitian

open Set Filter
open scoped Topology

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}

structure RightDeck (X : FlatCover F Ω) : Prop where
  one : ∀ p, X.deck 1 p = p
  mul : ∀ a b p, X.deck (a * b) p = X.deck b (X.deck a p)
  free : ∀ p, Function.Injective (fun a => X.deck a p)

namespace Sheet

variable (S T : Sheet X)

def transitions : Set F :=
  {a | ∃ z ∈ S.region ∩ T.region, X.deck a (S.lift z) = T.lift z}

theorem transition_labels (hd : RightDeck X) (G : Subgroup F) (hg : transitions S T ⊆ G)
    {a b : F} {p : Ω} (ha : S.Label a p) (hb : T.Label b p) :
    a ∈ G ↔ b ∈ G := by
  have he : X.deck (a * b⁻¹) (S.lift (X.z p)) = T.lift (X.z p) := by
    rw [hd.mul, ha.2]
    refine (congrArg (X.deck b⁻¹) hb.2.symm).trans ?_
    rw [← hd.mul, mul_inv_cancel, hd.one]
  have hm : a * b⁻¹ ∈ G := hg ⟨X.z p, ⟨ha.1, hb.1⟩, he⟩
  constructor
  · intro h
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using G.mul_mem (G.inv_mem hm) h
  · intro h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using G.mul_mem hm h

theorem transitions_generate [PreconnectedSpace Ω] (hd : RightDeck X)
    (hcov : X.base ⊆ S.region ∪ T.region) (hn : (S.region ∩ T.region).Nonempty) :
    Subgroup.closure (transitions S T) = ⊤ := by
  let G := Subgroup.closure (transitions S T)
  let P := fun a p => S.Label a p ∨ T.Label a p
  have hex (p) : ∃ a, P a p := by
    rcases hcov (X.proj p).property with h | h
    · obtain ⟨a, ha⟩ := S.exists_label h
      exact ⟨a, .inl ha⟩
    obtain ⟨a, ha⟩ := T.exists_label h
    exact ⟨a, .inr ha⟩
  have he {p a b} (ha : P a p) (hb : P b p) : a ∈ G ↔ b ∈ G := by
    rcases ha with h | h <;> rcases hb with k | k
    · rw [hd.free _ (h.2.trans k.2.symm)]
    · exact S.transition_labels T hd G Subgroup.subset_closure h k
    · exact (S.transition_labels T hd G Subgroup.subset_closure k h).symm
    · rw [hd.free _ (h.2.trans k.2.symm)]
  let B := {p | ∃ a ∈ G, P a p}
  have hm {p a} (h : P a p) : p ∈ B ↔ a ∈ G :=
    ⟨fun ⟨_, hk, hl⟩ => (he hl h).mp hk, fun hk => ⟨a, hk, h⟩⟩
  have ht (p : Ω) : ∀ᶠ q in 𝓝 p, q ∈ B ↔ p ∈ B := by
    obtain ⟨a, ha⟩ := hex p
    have hh : ∀ᶠ q in 𝓝 p, P a q := ha.elim
      (fun h => h.nearby.mono fun _ k => .inl k) (fun h => h.nearby.mono fun _ k => .inr k)
    exact hh.mono fun _ h => (hm h).trans (hm ha).symm
  have ho : IsClopen B :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp => (ht p).mono fun _ h => mt h.mp hp),
      isOpen_iff_mem_nhds.mpr fun p hp => (ht p).mono fun _ h => h.mpr hp⟩
  obtain ⟨z, hz, _⟩ := hn
  have hh (a : F) : P a (X.deck a (S.lift z)) := by
    left
    unfold Label
    have hk : X.z (X.deck a (S.lift z)) = z := (congrArg Subtype.val (X.preserves a _)).trans (S.proj _ hz)
    rw [hk]
    exact ⟨hz, rfl⟩
  have hu := ho.eq_univ ⟨_, (hm (hh 1)).mpr G.one_mem⟩
  exact top_unique fun a _ => (hm (hh a)).mp (hu.symm ▸ mem_univ _)

end Sheet
end ZilberPink.Energy.Hermitian
