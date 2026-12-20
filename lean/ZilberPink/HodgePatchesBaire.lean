import ZilberPink.HodgePatchesBase

/-!
# An interior patch supplies an arithmetic point and separated parameters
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

theorem Covered.interior [BaireSpace A] (h : Covered A A) (ha : A.Nonempty) :
    ∃ (K : Set (Vec q)), Piece A K ∧ ∃ y ∈ A, ∀ᶠ z in 𝓝 y, z ∈ A → z ∈ K := by
  obtain ⟨U,hU,hp,ht⟩ := h
  haveI : Countable U := hU.to_subtype
  haveI : Nonempty A := ha.to_subtype
  let C := fun K : U => (Subtype.val : A → Vec q) ⁻¹' K.val
  have hc (K : U) : IsClosed (C K) := (hp K.val K.property).compact.isClosed.preimage continuous_subtype_val
  have he : ⋃ K, C K = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨K,hK,hz⟩ := ht z.property
    exact mem_iUnion_of_mem (⟨K,hK⟩ : U) hz
  obtain ⟨K,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hc he
  have hv := mem_interior_iff_mem_nhds.mp hy
  rw [nhds_subtype_eq_comap] at hv
  obtain ⟨U,hU,hv⟩ := mem_comap.mp hv
  refine ⟨K.val,hp K.val K.property,y.val,y.property,?_⟩
  filter_upwards [hU] with z hz ha
  exact hv (show (⟨z,ha⟩ : A) ∈ Subtype.val ⁻¹' U from hz)

theorem Piece.arithmetic (h : Piece A K) (hs : SliceIsolation A) (hy : y ∈ A)
    (hh : ∀ᶠ z in 𝓝 y, z ∈ A → z ∈ K) : ∃ᶠ z in 𝓝 y, z ∈ K ∧ ∀ i, IsAlgebraic ℚ (z i) := by
  obtain ⟨k,s,hk,hg⟩ := h.graph
  apply ((hg y (hh.self_of_nhds hy)).and_eventually (eventually_eventually_nhds.mpr hh)).mono
  rintro z ⟨⟨hz,he⟩,hh⟩
  have hK := hh.self_of_nhds hz
  exact ⟨hK,hs z hz k s he (hh.mono fun _ hu hv => hk (hu hv) hK)⟩

theorem Covered.separated [BaireSpace A] (h : Covered A A) (ha : A.Nonempty)
    (hs : SliceIsolation A) (hd : LocallyDense A T) :
    ∃ z ∈ A, (∀ i, IsAlgebraic ℚ (z i)) ∧ ∃ᶠ y in 𝓝 z, y ∈ A ∧ Separation.SeparatedOn T y := by
  obtain ⟨K,h,y,hy,hg⟩ := h.interior ha
  obtain ⟨u,hu,hK,hp⟩ := h.transfer
  have he := hd u hu y hy (hg.mono fun _ hh hz => hK (hh hz))
  obtain ⟨z,hz,ht⟩ := (h.arithmetic hs hy hg).exists
  exact ⟨z,h.inside hz,ht,he ▸ hp z hz ht⟩

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
