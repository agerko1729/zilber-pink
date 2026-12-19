import ZilberPink.RiemannArithmeticKrull
import ZilberPink.RiemannArithmeticProfinite

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

variable {z : punctured P} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val)

def extension (g : galoisGroup z) : baseAut z := g.property.choose

theorem extends_extension (g : galoisGroup z) : Extends (extension g).val g.val := g.property.choose_spec

include hP hz in
private theorem same_action (g : galoisGroup z) (σ : baseAut z) (h : Extends σ.val g.val) :
    profiniteAction z (extension g) = profiniteAction z σ := by
  refine profiniteAction_congr hP hz fun t ht => ?_
  let a : Kbar := ⟨t,mem_algebraicClosure_iff.mpr ht⟩
  exact ((extends_extension g) a).trans (h a).symm

/-- The group acts on the actual profinite completion of the topological
fundamental group. Its action is characterized by monodromy in finite covers. -/
def galoisAction : galoisGroup z →* MulAut (Completed z) where
  toFun g := profiniteAction z (extension g)
  map_one' := (same_action hP hz 1 1 (fun _ => rfl)).trans (map_one _)
  map_mul' g k := (same_action hP hz (g*k) (extension g * extension k)
    ((extends_extension g).mul (extends_extension k))).trans (map_mul _ _ _)

theorem galoisAction_eq (g : galoisGroup z) (σ : baseAut z) (h : Extends σ.val g.val) :
    galoisAction hP hz g = profiniteAction z σ := same_action hP hz g σ h

theorem galoisAction_matches (g : galoisGroup z) (σ : baseAut z) (h : Extends σ.val g.val)
    (a : Completed z) (M N : Model P n) (e : M.Conjugate σ.val N) (x : M.layer z) :
    e.lift σ.property.1 (M.turn z a x) = N.turn z (galoisAction hP hz g a) (e.lift σ.property.1 x) := by
  rw [galoisAction_eq hP hz g σ h]
  exact matches_profiniteAction z σ a n M N e x

theorem galoisAction_unique (g : galoisGroup z) (σ : baseAut z) (h : Extends σ.val g.val)
    (a b : Completed z) : Substitution.Matches σ a b ↔ b = galoisAction hP hz g a := by
  rw [galoisAction_eq hP hz g σ h]
  exact ⟨fun hb => Substitution.Matches.unique (enough P) hb (matches_profiniteAction z σ a),
    fun he => he.symm ▸ matches_profiniteAction z σ a⟩

theorem continuous_galoisAction :
    Continuous (fun t : galoisGroup z × Completed z => galoisAction hP hz t.1 t.2) := by
  refine continuous_substitution hP hz extension fun a ha t => ?_
  let x : Kbar := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually (galois_eventually_eq x t.val)] with g hg
  exact ((extends_extension g) x).trans ((congrArg Subtype.val hg).trans ((extends_extension t) x).symm)

theorem continuous_galoisAction_apply (g : galoisGroup z) : Continuous (galoisAction hP hz g) :=
  continuous_profiniteAction _ _

end
end ZilberPink.RiemannCover
