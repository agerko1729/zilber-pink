import ZilberPink.ClosedFamilyPlane
import ZilberPink.ClosedFamilyMetric

/-! A moving system read on the universal cover of the limiting plane.
Only on regions fixed by the change of plane is holomorphy required. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine PlaneVariation Arithmetic

variable {P : Finset ℂ} {x : punctured P}

structure Sample (x : punctured P) (w : ℤ) (a : Fin r → ℤ) (Q : Square ℚ r) where
  D : Finset ℂ
  e : punctured P ≃ₜ punctured D
  V : Variation (model D) r
  weight : V.weight = w
  label : V.label = a
  form : V.Q (mark (e x)) = Q

namespace Sample
variable (s : Sample x w a Q)

def map : C((model P).Points,(model s.D).Points) :=
  ⟨classicalLine s.D ∘ s.e ∘ (classicalLine P).symm,(classicalLine s.D).continuous.comp
    (s.e.continuous.comp (classicalLine P).symm.continuous)⟩

def rep : (model P).Loops (mark x) →* Square ℤ r :=
  (s.V.integerPiMatrices (mark (s.e x))).comp (FundamentalGroup.map s.map ((model P).point (mark x)))

def frame (q : Surface x) := s.V.weilFrame (x:=mark (s.e x)) (imagePath s.map q)

theorem equivariant : Equivariant (A:=plane P) Q s.rep s.frame := by
  intro g
  obtain ⟨e,he,hi,hq,hh⟩ := equivariant_weilFrame (A:=plane s.D) s.V (mark (s.e x)) (FundamentalGroup.map s.map _ g)
  rw [s.form] at hq
  refine ⟨e,he,hi,hq,fun q => ?_⟩
  let F := fun q => e.l * s.V.weilFrame (x:=mark (s.e x)) q
  exact (congrArg F (imagePath_deck s.map g q)).trans (hh _)

def Fixes (U : Set ℂ) := ∀ z : punctured P, z.val ∈ U → (s.e z).val = z.val

theorem horizontal {b : ℂ → Surface x} {U : Set ℂ} (ho : IsOpen U)
    (hU : U ⊆ punctured P) (hb : ∀ z ∈ U, ContinuousAt b z ∧ (b z).proj = (model P).point (line P z))
    (hf : s.Fixes U) (z : ℂ) (hz : z ∈ U) : HorizontalAt w a Q (s.frame ∘ b) z := by
  let L := imagePath s.map ∘ b
  have hc : ContinuousAt L z := (continuous_imagePath s.map).continuousAt.comp (hb _ hz).1
  have h (t) (ht : t ∈ U) : coord ((model s.D).value (L t).proj) = t := by
    change (s.e ((classicalLine P).symm (b t).proj)).val = _
    have he : ((classicalLine P).symm (b t).proj).val = t := by
      rw [(hb _ ht).2]
      exact coord_line (hU ht)
    rw [hf _ (he.symm ▸ ht),he]
  have hn : z ∉ s.D := (h z hz) ▸ coord_notMem _
  have ha : (model s.D).HolomorphicCurveAt (fun t => (model s.D).value (L t).proj) z := by
    apply (line_curve s.D z hn).congr
    filter_upwards [ho.eventually_mem hz] with t ht
    exact (congrArg (line s.D) (h t ht).symm).trans (line_coord _)
  have he := s.V.horizontal_weilFrame (x:=mark (s.e x)) hc ha
  rw [s.weight,s.label,s.form] at he
  exact he

end Sample

end
end ZilberPink.Coordinates.ClosedFamily
