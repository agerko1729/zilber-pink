import ZilberPink.MotionReturnDisk
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Category, closure and scalar obstructions to filling a complex disk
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open AffineLine RiemannCover.Inertia Physical ScottMotion Energy.Characters LowerDimension

variable {K : Set ℂ} {a : ℂ}

theorem FillsDisk.mono {T : Set ℂ} (hs : FillsDisk K a) (ht : K ⊆ T) : FillsDisk T a := by
  obtain ⟨U,hU,hh⟩ := hs
  have hi : U \ T ⊆ U \ K := fun _ hz => ⟨hz.1,fun he => hz.2 (ht he)⟩
  exact ⟨U,hU,hh.mono hi⟩

theorem FillsDisk.interior_closure (h : FillsDisk K a) : a ∈ interior (closure K) := by
  obtain ⟨U,hU,hK⟩ := h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨z,⟨hz,ht⟩,he⟩ := mem_closure_iff_nhds.mp (hK.dense_compl ℂ y) _ (inter_mem hV hy)
  exact ⟨z,hz,by by_contra hn;exact he ⟨ht,hn⟩⟩

theorem FillsDisk.nonmeagre (h : FillsDisk K a) : ¬ IsMeagre K := by
  obtain ⟨U,hU,hK⟩ := h
  intro hn
  have hs (z : ℂ) : IsMeagre ({z} : Set ℂ) := by
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense,isClosed_singleton.closure_eq,interior_singleton]
  have ht : IsMeagre (U \ K) := by
    apply (isMeagre_biUnion hK (fun z _ => hs z)).mono
    exact fun z hz => mem_iUnion_of_mem z (mem_iUnion_of_mem hz (mem_singleton _))
  apply not_isMeagre_of_isOpen isOpen_interior ⟨a,mem_interior_iff_mem_nhds.mpr hU⟩
  exact (hn.union ht).mono fun z hz => by
    by_cases he : z ∈ K
    · exact .inl he
    · exact .inr ⟨interior_subset hz,he⟩

theorem FillsDisk.uncountable_im (h : FillsDisk K a) : ¬ (Complex.im '' K).Countable := by
  obtain ⟨U,hU,hK⟩ := h
  intro hn
  let f := fun t : ℝ => (a.re : ℂ) + (t:ℂ)*Complex.I
  have hf : Continuous f := by unfold f;fun_prop
  have he : f a.im = a := Complex.re_add_im a
  obtain ⟨z,hz,hh⟩ := mem_closure_iff_nhds.mp ((hn.union (hK.image Complex.im)).dense_compl ℝ a.im)
    _ ((he ▸ hf.tendsto a.im) hU)
  have hi : (f z).im = z := by simp [f]
  by_cases ht : f z ∈ K
  · exact hh (.inl ⟨_,ht,hi⟩)
  · exact hh (.inr ⟨_,⟨hz,ht⟩,hi⟩)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
