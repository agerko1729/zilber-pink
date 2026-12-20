import ZilberPink.IsolationTransferLevel

/-!
# Lifting prescribed unmarked coefficients into integral frames via a full auxiliary projection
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

def RealizesNearby (W : Slots a l → Ring h) (s : Fin l → Fin h) (w : ℂ) (p : Vec (h+r*r)) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ᶠ y in 𝓝 (base h r p), Specialization.Specializes (base h r p) y →
    ∃ t ∈ U, base h r t = y ∧ IntegralAt W (fun y => y ∘ s) w t

include H in
theorem realizesNearby_of_rank {W : Slots a l → Ring h} {s : Fin l → Fin h}
    (hp : BasedPresentation W (fun y => y ∘ s) V x p)
    (π : Fin h → Fin q) (hπ : u ∘ π = base h r p)
    {k : ℕ} (A : Specialization.Chart u k) (hk : k ≤ H.rank (aux d P.card b q)) :
    RealizesNearby W s x.val p := by
  let y := pack (allData Y (numbered P) b Z T u) L
  let f := aux d P.card b q
  let i := fun j : Fin h => entryIdx d P.card b q (.inr (.inr (π j)))
  let ρ := fun j : Fin P.card => Fintype.equivFin (Packet d P.card (count r b q)) (.inr (.inl j))
  obtain ⟨R,hR⟩ := hp.realized
  obtain ⟨F,hF,hh⟩ := IsolationTransfer.lift_integral (s:=s) (u:=ρ) hp.poles hp.denominator hp.normal R hR H.based
  have ht : Tendsto (unmark N ∘ D.g) (𝓝 0) (𝓝 (unmark N y)) := by
    have h := D.analytic.continuousAt.tendsto
    rw [D.center] at h
    exact (changeMark_analytic N⁻¹ y).continuousAt.tendsto.comp h
  intro U hU
  have he : f (source D 0) = u := aux_center D
  have hi : base _ _ (unmark N y) ∘ i = base h r p := by
    rw [base_unmark,show y = pack _ L from rfl,base_pack]
    exact (congrArg (fun w : Vec q => w ∘ π) (aux_read Y (numbered P) Z T u)).trans hπ
  have hI : ∀ᶠ t in 𝓝 0, BettiLevel S D (primary d P.card b q) (universalQ d P.card b q) e V N t →
      ∃ z ∈ U, base h r z = f (source D t) ∘ π ∧ IntegralAt W (fun y => y ∘ s) x.val z := by
    filter_upwards [D.lands,H.integral_level,ht.eventually hh,(hF.comp ht).eventually hU] with t hs hl hh hz ht
    have hI := (H.returnsIntegral_iff (remark_unmark (D.g t) H.mark).symm).mp (hl ht)
    have hv : Specialization.Specializes (base _ _ (unmark N y)) (base _ _ (unmark N (D.g t))) := by
      rw [base_unmark,base_unmark];exact specializes_base hs
    obtain ⟨_,hI,hv,_⟩ := hh hv hI
    refine ⟨_,hz,funext fun j => ?_,hI⟩
    have h := hv j (i j) (congrFun hi j).symm
    rw [Function.comp_apply,base_unmark] at h
    exact h
  obtain ⟨J,hj,h₀,hh⟩ := H.full_projection (f:=f) (he.symm ▸ A) (aux_regular D) hk
  rw [he] at hj h₀ hh
  have ht := hj.continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨M,hM,hm,hv⟩ := LowerDimension.lift_projection u π
  rw [hπ] at hM hm hv
  have hc := hM.continuousAt.tendsto
  rw [hm] at hc
  filter_upwards [hv,hc.eventually hh,(ht.comp hc).eventually hI] with v hv hh hI hs
  obtain ⟨hs,hv⟩ := hv hs
  obtain ⟨hl,_,he⟩ := hh (mem_parameterClosure.mpr hs)
  obtain ⟨z,hz,ht,hi⟩ := hI hl
  exact ⟨z,hz,ht.trans ((congrArg (fun w : Vec q => w ∘ π) he).trans hv),hi⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
