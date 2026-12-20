import ZilberPink.HodgePatchesBase

/-!
# Compact graph pieces in a projected analytic chart
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

def At (A : Set (Vec q)) (u z : Vec q) :=
  z ∈ A ∧ z ∈ parameterClosure u ∧ ((∀ i, IsAlgebraic ℚ (z i)) →
    ∃ᶠ y in 𝓝 z, y ∈ A ∧ Separation.SeparatedOn (parameterClosure u) y)

theorem piece_of_graph {g : Vec k → Vec q} {a : Vec k} (s : Fin k → Fin q)
    (h : ∀ᶠ z in 𝓝 a, ContinuousAt g z ∧ select s (g z) = z ∧ At A (g a) (g z)) :
    ∃ K : Set (Vec q), Piece A K ∧ ∀ᶠ z in 𝓝 a, g z ∈ K := by
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp (eventually_eventually_nhds.mpr h)
  let D := Metric.closedBall a (R/2)
  let K := g '' D
  have ht (u) (hu : u ∈ D) := hh (Metric.closedBall_subset_ball (half_lt_self hR) hu)
  have he (u) (hu : u ∈ D) := (ht u hu).self_of_nhds
  have hk : IsCompact K := (isCompact_closedBall a _).image_of_continuousOn (fun u hu => (he u hu).1.continuousWithinAt)
  have hp : ∀ z ∈ K, At A (g a) z := by
    rintro z ⟨u,hu,rfl⟩
    exact (he u hu).2.2
  have hj : InjOn (select s) K := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hh
    exact congrArg g ((he u hu).2.1.symm.trans (hh.trans (he v hv).2.1))
  have hd : ∀ z ∈ K, ∃ᶠ y in 𝓝 z, y ∈ A ∧ ∀ i, IsAlgebraic ℚ (y (s i)) := by
    rintro z ⟨u,hu,rfl⟩ hn
    obtain ⟨t,⟨ht,hn⟩,hy,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _
      ((ht u hu).and ((he u hu).1.tendsto.eventually hn))
    exact hn ⟨ht.2.2.1,fun i => (show t i = g t (s i) from (congrFun ht.2.1 i).symm) ▸ hy i⟩
  refine ⟨K,⟨hk,fun z hz => (hp z hz).1,⟨k,s,hj,hd⟩,g a,h.self_of_nhds.2.2.1,
    fun z hz => (hp z hz).2.1,fun z hz => (hp z hz).2.2⟩,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ (half_pos hR)] with z hz
  exact mem_image_of_mem _ hz

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
