import ZilberPink.ScottCircuit
import ZilberPink.InertiaPacket

/-!
# A generating circuit around the finite punctures and infinity
-/

namespace ZilberPink.Scott

open Function Set

def Circuit.map {G H : Type} [Group G] [Group H] {n : ℕ} {a : Fin n → G}
    (c : Circuit a) (f : G →* H) (hf : Surjective f) : Circuit (f ∘ a) where
  stops := f ∘ c.stops
  start := by simp [c.start]
  finish := by simp [c.finish]
  step i := by rcases c.step i with h | h <;> simp [h]
  generates := by rw [range_comp,← MonoidHom.map_closure,c.generates,Subgroup.map_top_of_surjective _ hf]

end ZilberPink.Scott

namespace ZilberPink.RiemannCover.Inertia

open Function Set PathCover

variable {P : Finset ℂ} {z : punctured P} {n : ℕ}

structure MeridianCircuit (z : punctured P) (n : ℕ) where
  place : Fin n → Place
  distinct : Injective place
  places : range place = insert none (some '' (P : Set ℂ))
  loop : Fin n → Loops z
  circuit : Scott.Circuit loop
  meridian : ∀ i, Meridian (place i) (loop i)

theorem MeridianCircuit.permutes (A : MeridianCircuit z n) (σ : baseAut z) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (A.place i).conjugate σ.val = A.place (e i) := by
  have h (i : Fin n) : (A.place i).conjugate σ.val ∈ range A.place := by
    have hi := mem_range_self (f := A.place) i
    rw [A.places] at hi ⊢
    rcases hi with he | ⟨t,ht,he⟩
    · simp [he,Place.conjugate]
    rw [← he]
    exact Or.inr ⟨σ.val t,(σ.property.2 t).mp ht,rfl⟩
  choose f hf using h
  have hi : Injective f := by
    intro i j he
    apply A.distinct
    have hh := (hf i).symm.trans ((congrArg A.place he).trans (hf j))
    exact (Equiv.optionCongr σ.val.toEquiv).injective hh
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,fun i => (hf i).symm⟩

end ZilberPink.RiemannCover.Inertia

namespace ZilberPink.Coordinates.AffineLine

open RiemannCover.Inertia

variable {P : Finset ℂ} {x : Space P} {n : ℕ}
    (A : MeridianCircuit (planePoint x) n)

noncomputable def circuitLoop : Fin n → (model P).Loops x :=
  (MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).symm ∘ A.loop

theorem circuitLoop_meridian (i : Fin n) : Meridian (A.place i) (planeLoops x (circuitLoop A i)) := by
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  change Meridian _ (e (e.symm _))
  rw [MulEquiv.apply_symm_apply]
  exact A.meridian i

noncomputable def modelCircuit : Scott.Circuit (circuitLoop A) :=
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  A.circuit.map e.symm.toMonoidHom e.symm.surjective

end ZilberPink.Coordinates.AffineLine
