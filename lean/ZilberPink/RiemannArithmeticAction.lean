import ZilberPink.RiemannArithmeticSimultaneous

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace Presentations

structure Probe (z : punctured P) (good : ∀ {n}, Model P n → Prop) where
  n : ℕ
  M : Model P n
  ok : good M
  point : M.layer z

theorem continuous_of_turn {X : Type*} [TopologicalSpace X]
    {good : ∀ {n}, Model P n → Prop} (h : Presentations P good) {z : punctured P} {f : X → Completed z}
    (hf : ∀ (n : ℕ) (M : Model P n), good M → ∀ u : M.layer z, Continuous (fun x => M.turn z (f x) u)) :
    Continuous f := by
  let E (a : Completed z) (i : Probe z good) := i.M.turn z a i.point
  have hc : Continuous E := continuous_pi fun i => i.M.continuous_turn z i.point
  have hi : Injective E := fun _ _ he => h.separates z fun n M hM x => congrFun he ⟨n,M,hM,x⟩
  apply (hc.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
  exact continuous_pi fun i => hf i.n i.M i.ok i.point

end Presentations

namespace Substitution

variable (hP : Enough P) (z : punctured P)

def send (σ : baseAut z) (a : Completed z) := (exists_matches hP σ a).choose

theorem matches_send (σ : baseAut z) (a : Completed z) : Matches σ a (send hP z σ a) :=
  (exists_matches hP σ a).choose_spec

theorem send_inv (σ : baseAut z) (a : Completed z) :
    send hP z σ⁻¹ (send hP z σ a) = a :=
  Matches.unique hP (matches_send hP z _ _) (matches_send hP z σ a).symm

def equiv (σ : baseAut z) : MulAut (Completed z) where
  toFun := send hP z σ
  invFun := send hP z σ⁻¹
  left_inv := send_inv hP z σ
  right_inv a := by simpa only [inv_inv] using send_inv hP z σ⁻¹ a
  map_mul' a b := Matches.unique hP (matches_send hP z σ (a*b))
    ((matches_send hP z σ a).mul (matches_send hP z σ b))

/-- Arithmetic substitution on the profinite fundamental group. -/
def action : baseAut z →* MulAut (Completed z) where
  toFun := equiv hP z
  map_one' := MulEquiv.ext fun a => Matches.unique hP (matches_send hP z 1 a) (Matches.ident a)
  map_mul' σ τ := MulEquiv.ext fun a => (Matches.comp_unique hP (matches_send hP z τ a)
    (matches_send hP z σ _) (matches_send hP z (σ*τ) a)).symm

theorem matches_action (σ : baseAut z) (a : Completed z) : Matches σ a (action hP z σ a) :=
  matches_send hP z σ a

theorem continuous_action (σ : baseAut z) : Continuous (action hP z σ) := by
  refine hP.continuous_of_turn fun n M hM u => ?_
  obtain ⟨N,e⟩ := hM (σ⁻¹).val (σ⁻¹).property.2
  let q := e.lift (σ⁻¹).property.1
  have hc : Continuous q := continuous_of_discreteTopology
  refine (hc.isClosedEmbedding (e.lift_injective _)).isEmbedding.isInducing.continuous_iff.mpr ?_
  have he : q ∘ (fun a => M.turn z (action hP z σ a) u) = fun a => N.turn z a (q u) :=
    funext fun a => (matches_action hP z σ a).symm n M N e u
  rw [he]
  exact N.continuous_turn z _

end Substitution

end
end ZilberPink.RiemannCover
