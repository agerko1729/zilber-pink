import ZilberPink.LowFamilyPaths
import ZilberPink.HodgeExceptionTransport
import ZilberPink.CharacterEnergyNear

/-!
# Hodge realizations on the covering of based matrix representations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

def represents (b : (D.sheets (Mat r)).Total) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (V : Variation (model (D.X b.proj).P) r) : Prop :=
  V.weight = w ∧ V.label = a ∧ form V (D.X b.proj).w = Q ∧
    ∀ g, V.loopMatrices (classicalLine _) (D.X b.proj).w g = b.label g

def possible (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) : Set (D.sheets (Mat r)).Total :=
  {b | ∃ V, D.represents b w a Q V}

def aligned (b c : (D.sheets (Mat r)).Total) (S : Set (Path (D.X b.proj).w (D.X b.proj).w))
    (e : Change (D.X b.proj) (D.X c.proj)) : Prop :=
  (∀ g, c.label (e.loops g) = b.label g) ∧ ∀ γ ∈ S, ∀ t, (e.onPath γ t).val = (γ t).val

theorem near_aligned (hm : D.stationary) (hs : S.Finite) :
    ∀ᶠ c in 𝓝 b, ∃ e, D.aligned b c S e := by
  have hh := D.exists_slide hm b.proj S hs
  filter_upwards [(D.sheets (Mat r)).covering.continuous.continuousAt.eventually hh,
    (D.sheets (Mat r)).eventually_point b] with c hc hj
  obtain ⟨h,e,he,hg⟩ := hc
  obtain ⟨k,hk⟩ := hj
  have hr : c.label = transfer ((D.chart b.proj).e _ h).loops b.label :=
    eq_of_heq (Sheets.Total.mk.inj hk).2
  refine ⟨e,fun g => ?_,hg⟩
  rw [hr,← he]
  exact congrArg b.label (e.loops.symm_apply_apply g)

theorem aligned_change {e : Change (D.X b.proj) (D.X c.proj)} {f : Change (D.X b.proj) (D.X d.proj)}
    (he : D.aligned b c S e) (hf : D.aligned b d S f) :
    D.aligned c d (e.onPath '' S) (e.symm.trans f) := by
  constructor
  · intro g
    obtain ⟨z,rfl⟩ := e.loops.surjective g
    rw [Change.loops_trans,Change.loops_symm,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,hf.1,he.1]
  · rintro _ ⟨u,hu,rfl⟩ t
    change f.map (e.map.symm (e.map (u t).val)) = (e.onPath u t).val
    rw [e.map.symm_apply_apply]
    exact (hf.2 u hu t).trans (he.2 u hu t).symm

theorem aligned_range {e : Change (D.X b.proj) (D.X c.proj)} (he : D.aligned b c S e) :
    range c.label = range b.label := by
  rw [← e.loops.surjective.range_comp c.label,show c.label ∘ e.loops = b.label from funext he.1]

end Family
end
end ZilberPink.Energy.Characters
