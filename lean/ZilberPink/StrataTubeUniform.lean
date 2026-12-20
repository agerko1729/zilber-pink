import ZilberPink.StrataTubeScalar
import ZilberPink.StrataTubeCut

/-!
# A uniform exceptional set in every arity, including dependent puncture tuples
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

theorem exceptionalTuples_meagre (d : ℕ) :
    IsMeagre (exceptionalTuples d d) ∧ Dense (exceptionalTuples d d)ᶜ := by
  have h := small_exceptionalTuples d d
  exact ⟨h.meagre_preimage continuous_id (fun _ ht => ht.dense_complement),h.dense_complement⟩

theorem AlwaysExceptional.projection (h : AlwaysExceptional P)
    {c : Fin d → Fin P.card} (hc : Isolates (numbered P) c) (a : Vec l) (ha : ∀ i, a i ∈ P) :
    a ∈ exceptionalTuples d l := by
  obtain ⟨w,hw,hn⟩ := exists_mark P
  obtain ⟨D,_,hf,he⟩ := exists_ordered_envelope P hw hn
  exact D.exceptional_tuple (h w hw D) (D.dimension_of_isolates hf he hc) a ha

theorem AlwaysExceptional.tuple (u : Vec d) (h : AlwaysExceptional (Finset.univ.image u)) :
    u ∈ exceptionalTuples d d := by
  obtain ⟨w,hw,hn⟩ := exists_mark (Finset.univ.image u)
  obtain ⟨D,hd,_,_⟩ := exists_ordered_envelope _ hw hn
  have hk : (Finset.univ.image u).card ≤ d := by
    simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_image_le (s := Finset.univ) (f := u))
  unfold sdim at hd
  exact D.exceptional_tuple (h w hw D) (by omega) u (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem realization_of_not_alwaysExceptional (h : ¬ AlwaysExceptional P)
    {r : ℕ} (V : Variation (model P) r) : Nonempty (V.MovingLoopRealization (smooth P)) := by
  unfold AlwaysExceptional at h
  push Not at h
  obtain ⟨w,hw,D,hy⟩ := h
  have he : ∀ U : Variation (model (D.F.X D.b).P) r, Nonempty (U.MovingLoopRealization (smooth _)) :=
    fun U => ⟨(D.F.realization_off_exceptional D.presents D.hj D.hp D.stationary (D.arithmeticMark hw) hy U).choose⟩
  rw [D.center] at he
  exact he V

theorem realization_of_tuple {u : Vec d} (h : u ∉ exceptionalTuples d d)
    {r : ℕ} (V : Variation (model (Finset.univ.image u)) r) : Nonempty (V.MovingLoopRealization (smooth _)) :=
  realization_of_not_alwaysExceptional (fun he => h (he.tuple u)) V

end TubeModel
end
end ZilberPink.Coordinates
