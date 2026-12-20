import ZilberPink.IntegralCentersRecover

/-!
# Every joint level approaches isolated unmarked integral presentations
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

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

variable {j : ℕ} {s : Fin j → Fin h} {b : Vec j → Vec n}

theorem base_unmark (N : Mat r) (a : Vec (h+r*r)) : base h r (unmark N a) = base h r a :=
  preserves_base _ _

theorem HodgeChart.isolated_on_slice (hx : IsAlgebraic ℚ x.val) (hb : H.patch id s b) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → (∀ i, IsAlgebraic ℚ (source C t (s i))) →
      IsolatedData W v x.val (unmark N (C.g t)) := by
  have he : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      source C (b (select s (source C t))) = source C t := hb.2.2.2.2
  filter_upwards [H.recover_integral_near hx,H.integral_level,eventually_eventually_nhds.mpr he] with t hJ hi he hl ha
  have h₀ : base h r (unmark N (C.g t)) = source C t := base_unmark N _
  refine ⟨(H.returnsIntegral_iff (remark_unmark _ H.mark).symm).mp (hi hl),?_⟩
  obtain ⟨J,hJ,hf⟩ := hJ hl
  rw [h₀]
  filter_upwards [hf,hJ.eventually he] with u hu hv hs hI
  obtain ⟨hh,hb⟩ := hu hs hI
  have hk : select s (source C (J u)) = select s (source C t) := by
    rw [hb]
    exact funext fun i => specializes_fixed_entry hs _ (ha i)
  exact hb.symm.trans ((hv hh).symm.trans (hk.symm ▸ he.self_of_nhds hl))

include H in
theorem HodgeChart.approach_isolated (hx : IsAlgebraic ℚ x.val) :
    ∃ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t ∧ IsolatedData W v x.val (unmark N (C.g t)) := by
  obtain ⟨j,s,b,hb⟩ := H.exists_patch (f:=id) (regular_base h r C.g)
  let y := select s (source C 0)
  have he : b y = 0 := hb.2.2.1
  have ht : Tendsto b (𝓝 y) (𝓝 0) := he ▸ hb.2.1.continuousAt.tendsto
  intro hn
  have hi := ht.eventually ((H.isolated_on_slice hx hb).and hn)
  obtain ⟨a,⟨⟨hh,he⟩,h,hn⟩,ha,_⟩ := mem_closure_iff_nhds.mp
    (Specialization.algebraic_dense y) _ (hb.2.2.2.1.and hi)
  exact hn ⟨hh,h hh (fun i => by rw [show source C (b a) (s i) = a i from congrFun he i];exact ha i)⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
