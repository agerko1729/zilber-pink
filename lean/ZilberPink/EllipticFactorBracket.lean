import ZilberPink.EllipticFactorGrade
import ZilberPink.EllipticFactorDecomposition

/-!
# Simultaneous projection onto all strictly lowering elliptic directions
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates Coupled UpperCharts
noncomputable section

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)

theorem coord_grade (i : I) : P.coord i (grade 1 a H) = D (-1) := by
  have he : Matrix.diagonal (fun j => ((2*label j-1:ℤ):ℂ)) = D (-1) := by
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [label,D]
  unfold coord
  rw [LinearMap.comp_apply,(P.compatible i).l_grade,grade,he]
  exact unrot_rot (polarized (P.pos i)).basis _

def bracket (S T : Mat r) : Mat r := S*T-T*S

theorem bracket_mem {S T : Mat r} (hs : S ∈ P.J) (ht : T ∈ P.J) : bracket S T ∈ P.J :=
  (rational_pointGroup 1 a H P.basis).commutator_mem_lie hs ht

theorem coord_bracket (i : I) {S T : Mat r} (hs : S ∈ P.J) (ht : T ∈ P.J) :
    P.coord i (bracket S T) = br (P.coord i S) (P.coord i T) := by
  let B := splitting (u i)
  have hb : B.det ≠ 0 := (polarized (P.pos i)).basis
  have hu (X Y : Mat 2) : unrot B (X*Y) = unrot B X * unrot B Y := by
    conv_rhs => rw [← unrot_rot hb (unrot B X * unrot B Y)]
    rw [rot_mul hb,rot_unrot hb,rot_unrot hb]
  unfold coord bracket br
  simp only [LinearMap.comp_apply,map_sub]
  rw [(P.q i).l_mul ((P.compatible i).respects_lie P.basis hs),
    (P.q i).l_mul ((P.compatible i).respects_lie P.basis ht),hu,hu]

theorem lift_lower {v : I → ℂ} (hv : v ∈ P.directions) :
    ∃ T ∈ P.J, ∀ i, P.coord i T = N (8*v i) := by
  obtain ⟨T,ht,rfl⟩ := hv
  let D₀ := grade 1 a H
  have hd : D₀ ∈ P.J := grade_mem_lie 1 a H P.basis
  let U := bracket D₀ T
  have hu : U ∈ P.J := P.bracket_mem hd ht
  refine ⟨bracket D₀ U - (2:ℂ) • U,P.J.sub_mem (P.bracket_mem hd hu) (P.J.smul_mem 2 hu),?_⟩
  intro i
  rw [map_sub,map_smul,P.coord_bracket i hd hu,show P.coord i U = _ from P.coord_bracket i hd ht,
    show P.coord i D₀ = D (-1) from P.coord_grade i,lower_projection]
  rfl

end
end ZilberPink.Legendre.Factors.Decomposition
