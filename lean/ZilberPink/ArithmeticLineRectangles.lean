import ZilberPink.ArithmeticLineTransfer

/-!
# The rectangle criterion with the actual arithmetic substitutions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineLine

open RiemannCover Trace Arithmetic

variable {P : Finset ℂ} (hP : ∀ a ∈ P, IsAlgebraic ℚ a) {x : Space P}
    (hx : IsAlgebraic ℚ (planePoint x).val) {r : ℕ} (V : Variation (model P) r)

/-- Comparison for this fixed group is an equivalent formulation of finite orbit.
    The existence assertion produces the markings, without asserting comparison. -/
theorem exists_galois_markings (hr : 0 < r) :
    let F := (model P).Loops x
    let Γ := galoisGroup (planePoint x)
    let α := galoisAction hP hx
    let ρ := V.integerPiMatrices x
    ∃ (s : ℕ) (_ : s ≤ r*r) (S T : Finset F)
      (B : Markings F (Completion F) S (Fin s) T Γ) (a : B.State),
      B.ι = eta F ∧ B.u = Subtype.val ∧ B.α = α ∧ B.e.val = 0 ∧
      (Trace.gram (B.ordinary a) B.w B.b).det ≠ 0 ∧
      coefficient a.full B.e = dyadicCharacter ρ ∧ IsOpen (B.kernel : Set Γ) ∧
      (B.KernelRectangles a ↔ (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite) ∧
      ((traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔ ∀ g : B.kernel, g • a = a) := by
  classical
  let α := galoisAction hP hx
  obtain ⟨D⟩ := V.squareSpan_smooth (smooth P) x
  obtain ⟨L,i,h₀,hi⟩ := D.exists_orderBasis_first hr
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp ((model P).fundamental_fg (smooth P) ((model P).point x))
  let W := hf.toFinset
  have hu : Subgroup.closure (range (Subtype.val : W → (model P).Loops x)) = ⊤ := by
    simpa [W] using hS
  obtain ⟨T,B,a,hι,hu',he,hi',_,hd,hc,h,h'⟩ :=
    D.exists_rectangle_criterion L hi _ hu α (galoisAction_apply_continuous hP hx)
  refine ⟨D.s,D.rank_le_square,W,T,B,a,hι,hu',he,by rwa [hi'],hd,by rwa [hi'],?_,h,h'⟩
  apply B.isOpen_kernel
  intro j
  rw [he]
  exact (galoisAction_continuous hP hx (B.ι (B.u j))).comp continuous_inv

end AffineLine

end
end ZilberPink.Coordinates
