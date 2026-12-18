import ZilberPink.DirectionalSubspace
import ZilberPink.GradeDerivative
import ZilberPink.GradeProjection
import ZilberPink.LieIdeal
import ZilberPink.LieInclusion

/-!
# Equality of orbit ranks along a family

The derivative of the Hodge grading has zero diagonal blocks in
the current Hodge splitting since the spectrum is fixed. Containment
of these directions in an ideal persists by constancy of the ranks
of the off-block projector. Thus the grading is constant modulo the
ideal and the point groups lie in the group at the reference point.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {d r : ℕ} {U : Set (Vec d)} {D : Vec d → Mat r}
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
variable {G : Set (Mat r)} {x y : Vec d}

theorem speed_grade_zero (ho : IsOpen U) (hb : ∀ t ∈ U, (D t).det ≠ 0)
    (hd : ∀ t ∈ U, ∀ i j, DifferentiableAt ℝ (fun u => grade w a (D u) i j) t)
    (hx : x ∈ U) (v : Vec d) {i j : Fin r} (hij : a i = a j) :
    ((D x)⁻¹ * speed (fun u => grade w a (D u)) x v * D x) i j = 0 := by
  let l := fun s : ℝ => x + s • v
  have he : l 0 = x := by simp [l]
  have hl : DifferentiableAt ℝ l 0 := by unfold l; fun_prop
  have ht : ∀ᶠ s in 𝓝 (0 : ℝ), (D (l s)).det ≠ 0 :=
    (hl.continuousAt.eventually (ho.mem_nhds (he.symm ▸ hx))).mono fun _ h => hb _ h
  have hf (p q : Fin r) : DifferentiableAt ℝ (fun t => grade w a (D (l t)) p q) 0 :=
    (hd _ (he.symm ▸ hx) p q).comp 0 hl
  have hz := grade_deriv_zero (D := fun t => D (l t)) ht hf hij
  dsimp only at hz
  rw [he] at hz
  exact hz

theorem group_le_of_equal_orbit (ho : IsOpen U) (hc : IsPreconnected U)
    (hp : ∀ t ∈ U, Polarized w a Q (D t))
    (hd : ∀ t ∈ U, ∀ i j, DifferentiableAt ℝ (fun u => grade w a (D u) i j) t)
    (hG : RationalGroup G) (hsub : ∀ t ∈ U, pointGroup w a (D t) ⊆ G)
    (hx : x ∈ U)
    (he : Filtered.rank (parabolicSpace a (D x))
        (lieSpace (rational_pointGroup w a (D x) (hp x hx).basis)) =
      Filtered.rank (parabolicSpace a (D x)) (lieSpace hG))
    (hy : y ∈ U) : pointGroup w a (D y) ⊆ pointGroup w a (D x) := by
  let hH := rational_pointGroup w a (D x) (hp x hx).basis
  let L := lieSpace hG
  let C := fun t => grade w a (D t)
  have hb : ∀ t ∈ U, (D t).det ≠ 0 := fun t ht => (hp t ht).basis
  have hT := torus_le_pointGroup w a (D x)
  have hCL : ∀ t ∈ U, C t ∈ L := fun t ht =>
    (hG.grade_mem_iff (hb t ht) (hb x hx) (hT.trans (hsub x hx))).mpr (hsub t ht)
  have hcont : ContinuousOn C U := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hd t ht i j).continuousAt
  obtain ⟨N, hoff, hn, hbr⟩ := offBlock_ideal_of_equal_orbit (hp x hx) hH hG (hsub x hx) hT he
  have hNL : N ≤ L := hn.trans (lieSpace_mono hH hG (hsub x hx))
  have hs : ∀ t ∈ U, ∀ v, speed C t v ∈ N := by
    intro t ht v
    apply GradeProjection.persists w a hNL hc hcont hb
      (fun t ht X hX => hbr _ (hCL t ht) X hX)
      (fun t ht X hX => hG.commutator_mem_lie (hCL t ht) hX)
      hx ht (fun _ hX hz => hoff ⟨hX, hz⟩) (speed_mem L ho hd hCL ht v)
    exact fun _ _ hij => speed_grade_zero ho hb hd ht v hij
  have hdx : C y - C x ∈ lieSpace hH := hn (sub_mem_of_speed_mem N ho hc hd hs hy hx)
  apply (hH.grade_mem_iff (hb y hy) (hb x hx) hT).mp
  have h := (lieSpace hH).add_mem hdx (show C x ∈ lieSpace hH from grade_mem_lie w a _ (hb x hx))
  rw [sub_add_cancel] at h
  exact h

end ZilberPink.Coordinates
