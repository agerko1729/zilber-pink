import ZilberPink.RiemannArithmeticGalois

/-!
# Pointed lifts to conjugate finite coverings
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

/-- Setwise preservation of the stabilizer of the marked lift. -/
def loopStabilizer (u : M.layer z) : Subgroup (baseAut z) where
  carrier := {σ | ∀ a, M.turn z (profiniteAction z σ a) u = u ↔ M.turn z a u = u}
  one_mem' := by intro a; simp
  mul_mem' {g h} hg hh := by
    intro a
    rw [map_mul]
    exact (hg _).trans (hh _)
  inv_mem' {g} hg := by
    intro a
    have h := (hg (profiniteAction z g⁻¹ a)).symm
    change _ ↔ M.turn z ((profiniteAction z g * profiniteAction z g⁻¹) a) u = u at h
    rw [← map_mul,mul_inv_cancel,map_one] at h
    exact h

variable [PathConnectedSpace M.Ω] (u : M.layer z)

theorem exists_lift {σ : baseAut z} (hs : σ ∈ loopStabilizer u) {N : Model P n} (h : M.Conjugate σ.val N) :
    ∃ F : Arrow M N, F.map u.val = h.map u.val := by
  obtain ⟨F,hF⟩ := Arrow.exists_of_loop_le u (h.lift σ.property.1 u) (by
    intro w hw
    let a := (profiniteAction z σ).symm (Trace.eta _ w)
    have he : profiniteAction z σ a = Trace.eta _ w := (profiniteAction z σ).apply_symm_apply _
    have hm : M.turn z a u = u := (hs a).mp (by rwa [he,M.turn_eta])
    have hv := matches_profiniteAction z σ a n M N h u
    rw [he,N.turn_eta,hm] at hv
    exact hv.symm)
  exact ⟨F,congrArg Subtype.val hF⟩

theorem lift_unique {N : Model P n} (F G : Arrow M N) (h : F.map u.val = G.map u.val) : F.map = G.map :=
  N.S.cover.eq_of_comp_eq F.continuous G.continuous (funext fun x => (F.proj x).trans (G.proj x).symm) u.val h

variable (hM : M.HasConjugates) (g : loopStabilizer u)

def conjugateModel : Model P n := (hM g.val.val g.val.property.2).choose
omit [PathConnectedSpace M.Ω] in
theorem conjugateSpec : M.Conjugate g.val.val (conjugateModel u hM g) := (hM g.val.val g.val.property.2).choose_spec
def pointedArrow : Arrow M (conjugateModel u hM g) :=
  (exists_lift u g.property (conjugateSpec u hM g)).choose
theorem pointedArrow_eq :
    (pointedArrow u hM g).map u.val = (conjugateSpec u hM g).map u.val :=
  (exists_lift u g.property (conjugateSpec u hM g)).choose_spec

/-- This right action covers inverse scalar conjugation. -/
def back (x : M.Ω) := (conjugateSpec u hM g).symm.map ((pointedArrow u hM g).map x)

end Model

end
end ZilberPink.RiemannCover
