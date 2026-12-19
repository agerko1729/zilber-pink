import ZilberPink.FrameConjugateGood
import ZilberPink.ArithmeticFrameFamily

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame MonoidAlgebra
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {h : M.IsArithmetic} {G : Type} [Group G] {D : Deck M G}

def moved (F : M.Ω → MonoidAlgebra ℂ G) (y : N.Ω) :=
  mapRingHom G σ.toRingHom (F (c.symm.map y))

theorem moved_coeff (F : M.Ω → MonoidAlgebra ℂ G) (g : G) :
    (fun y => (moved c F y).coeff g) = scalar c (fun x => (F x).coeff g) :=
  funext fun _ => mapRingHom_apply _ _ _

/-- A full group-algebra frame, including its regular inverse, on the
conjugate arithmetic covering model. -/
def frame (A : Frame D h) : Frame (deck c D) (arithmetic c h) where
  value := moved c A.value
  inverse := moved c A.inverse
  left _ := by rw [moved,moved,← map_mul,A.left,map_one]
  right _ := by rw [moved,moved,← map_mul,A.right,map_one]
  action g y := by
    have he : c.symm.map ((deck c D).act g y) = D.act g (c.symm.map y) :=
      c.symm_map _
    rw [moved,moved,he,A.action,map_mul]
    simp [of_apply]
  good g := by rw [moved_coeff]; exact good c (A.good g)
  inverse_regular g := by rw [moved_coeff]; exact regular c (A.inverse_regular g)

theorem coefficient (A : Frame D h) (i : Bool × G) :
    (frame c A).coefficient i = scalar c (A.coefficient i) := by
  rcases i with ⟨b,g⟩
  cases b
  · exact moved_coeff c A.inverse g
  · exact moved_coeff c A.value g

end
end ZilberPink.FrameConjugate
