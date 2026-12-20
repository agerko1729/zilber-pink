import ZilberPink.IsolationTransferEntry
import ZilberPink.LowFamilyRank

/-!
# An isolated scalar represented by an auxiliary coordinate cannot move on the Betti level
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

variable {b : ℕ} {Y : Space d P.card} {Z T : PolMat r} {u : Vec q} {L : Mat r}
    {D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n}
    [Fintype S] (H : HodgeChart D (primary d P.card b q) (universalQ d P.card b q) (universalB d P.card b q)
      (polesOf d P.card b q) e V x N S)
    {R : Set (Path x x)} {s : Fin l → Fin q} {O : Set (Vec q)}

open IsolationTransfer

include H in
theorem isolated_entry_level (j : Fin q) (hi : IsolationTransfer.Witness V x (u j)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S D (primary d P.card b q) (universalQ d P.card b q) e V N t →
      aux d P.card b q (source D t) j = u j := by
  let y := pack (allData Y (numbered P) b Z T u) L
  let i := entryIdx d P.card b q (.inr (.inr j))
  let π := fun j : Fin P.card => Fintype.equivFin (Packet d P.card (count r b q)) (.inr (.inl j))
  have he : base _ _ (unmark N y) i = u j := by
    rw [base_unmark,show y = pack _ L from rfl,base_pack]
    exact congrFun (aux_read Y (numbered P) Z T u) j
  have hh := hi.fixed (s:=π) H.based he
  have ht : Tendsto (unmark N ∘ D.g) (𝓝 0) (𝓝 (unmark N y)) := by
    have h := D.analytic.continuousAt.tendsto
    rw [D.center] at h
    exact (changeMark_analytic N⁻¹ y).continuousAt.tendsto.comp h
  filter_upwards [D.lands,H.integral_level,ht.eventually hh] with t ht hl hh ha
  have hI := (H.returnsIntegral_iff (remark_unmark (D.g t) H.mark).symm).mp (hl ha)
  have hs : Specialization.Specializes (base _ _ (unmark N y)) (base _ _ (unmark N (D.g t))) := by
    rw [base_unmark,base_unmark];exact specializes_base ht
  have hf := hh hs hI
  rw [Function.comp_apply,base_unmark] at hf
  exact hf

include H in
theorem isolated_entry_of_rank (j : Fin q) (hi : IsolationTransfer.Witness V x (u j))
    {k : ℕ} (A : Specialization.Chart u k) (hk : k ≤ H.rank (aux d P.card b q)) :
    IsAlgebraic ℚ (u j) := by
  let f := aux d P.card b q
  have he : f (source D 0) = u := aux_center D
  have hA : Specialization.Chart (f (source D 0)) k := he.symm ▸ A
  obtain ⟨J,hj,h₀,hh⟩ := H.full_projection hA (aux_regular D) hk
  rw [he] at hj h₀ hh
  have ht := hj.continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨y,⟨hy,he⟩,ha,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _
    (hh.and (ht.eventually (isolated_entry_level H j hi)))
  obtain ⟨hl,_,hw⟩ := hy (mem_parameterClosure.mpr hs)
  have hv : f (source D (J y)) j = u j := he hl
  rw [hw] at hv
  rw [← hv];exact ha _


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
