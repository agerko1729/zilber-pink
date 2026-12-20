import ZilberPink.MeridianOrbitCircle
import ZilberPink.MeridianOrbitLocal
import ZilberPink.MeridianOrbitAction
import ZilberPink.MeridianOrbitCompleted

/-! Parameter loops permute ordinary meridian classes without changing the number of turns. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open RiemannCover.Inertia

variable {a : X.G} {p : Place} {e : Change X Y}

theorem Slide.place (he : Slide e) (hp : p ∈ insert none (some '' (X.P : Set ℂ))) (ha : Meridian p a) :
    Meridian (Option.map e.map p) (e.loops a) := by
  rcases hp with rfl | ⟨t,ht,rfl⟩
  · exact he.infinity ha
  exact he.finite ht ha

theorem Slide.reorders {e : Change X X} (he : Slide e) {n : ℕ} (b : MeridianCircuit X.w n) :
    Reorders e.loops b.loop := by
  have hp (i) : b.place i ∈ insert none (some '' (X.P : Set ℂ)) := b.places ▸ mem_range_self i
  have hu (i) : Option.map e.map (b.place i) ∈ range b.place := by
    rw [b.places]
    rcases hp i with hi | ⟨t,ht,hi⟩
    · rw [hi];exact .inl rfl
    rw [←hi]
    exact .inr ⟨e.map t,(sites e) ▸ mem_image_of_mem e.map ht,rfl⟩
  choose f hf using hu
  have h : Injective f := fun i j hij => b.distinct ((Equiv.optionCongr e.map.toEquiv).injective
    ((hf i).symm.trans ((congrArg b.place hij).trans (hf j))))
  refine ⟨Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩,fun i => ?_⟩
  exact same_place (he.place (hp i) (b.meridian i)) ((hf i) ▸ b.meridian (f i))

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)
    {n : ℕ} (b : MeridianCircuit (D.X x).w n)

theorem reorders_family (g : FundamentalGroup B x) : Reorders (D.action x g) b.loop := by
  obtain ⟨e,he,hg⟩ := realizes_action D x g
  rw [hg]
  exact he.reorders b

end
end ZilberPink.MeridianOrbit
