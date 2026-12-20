import ZilberPink.HeckeExcessReal
import ZilberPink.HeckeExcessSeed

/-!
# Recovering a period graph after Zariski closure of its initial conditions
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Filter Coordinates PlaneGraph
open scoped Topology
noncomputable section

variable {k : ℕ}

def Together (G : Family k) : Prop := ∀ i j, (G i).x = (G j).x

def Ratios (G : Family k) : Prop := ∀ i, ∃ e : RationalChange 2, (G i).betti = e.l

def graphs (p : PrimeChart.Pol k) := {G : Family k | Together G ∧ Vanishes p G ∧ Ratios G}

namespace Seed
variable (u : Seed k)

def Good : Prop := ∀ i, x u i ∉ twice ∧ (A u i).det ≠ 0 ∧ (B u i).det ≠ 0

theorem good_state (G : Family k) : Good (state G 0) := fun i => by
  simp only [x_state,A_state,B_state]
  exact ⟨(G i).hx,(G i).det_A,(G i).det_B⟩

private theorem exists_one {a b : ℂ} {U V : Mat 2} (ha : a ∉ twice) (hb : b ∉ twice)
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (hw : wedge U V = 0) :
    ∃ C : MatchCurve, C.x = a ∧ C.y 0 = b ∧ C.A 0 = U ∧ C.B 0 = V := by
  let X := U * (frame a a)⁻¹
  let Y := V * (frame b b)⁻¹
  have hX : X.det ≠ 0 := by dsimp only [X]; rw [Matrix.det_mul]; exact mul_ne_zero hu (inv_det (det_frame ha))
  have hY : Y.det ≠ 0 := by dsimp only [Y]; rw [Matrix.det_mul]; exact mul_ne_zero hv (inv_det (det_frame hb))
  have hx : X * frame a a = U := by
    simp only [X,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_frame ha)),mul_one]
  have hy : Y * frame b b = V := by
    simp only [Y,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_frame hb)),mul_one]
  obtain ⟨f,hf,h₀,he⟩ := implicit_matching ha hb X Y hX hY (by rwa [hx,hy])
  let C : MatchCurve := ⟨a,f,ha,h₀.symm ▸ hb,hf,X,Y,hX,hY,he⟩
  exact ⟨C,rfl,h₀,by simpa [C,MatchCurve.A,MatchCurve.z,along] using hx,
    by simpa [C,MatchCurve.B,along,h₀] using hy⟩

variable {u}

theorem recover (h : Good u) (hy : ∀ i, y u i ∉ twice) (hw : ∀ i, wedge (A u i) (B u i) = 0) :
    ∃ G : Family k, state G 0 = u := by
  choose C hx hy' hA hB using fun i => exists_one (h i).1 (hy i) (h i).2.1 (h i).2.2 (hw i)
  refine ⟨C,?_⟩
  funext v
  rcases v with ⟨i,j|j|j⟩
  · fin_cases j
    · exact (x_state i C).trans (hx i)
    · exact hy' i
  · exact congrArg (fun T : Mat 2 => T j.1 j.2) (hA i)
  · exact congrArg (fun T : Mat 2 => T j.1 j.2) (hB i)

variable {p : PrimeChart.Pol k} {b : (base k).X}

private theorem on_closure (h : b ∈ closure (put '' graphs p)) (q : MvPolynomial (Index k) ℂ)
    (hz : ∀ G ∈ graphs p, MvPolynomial.eval (state G 0) q = 0) : MvPolynomial.eval (read b) q = 0 := by
  apply closure_minimal _ (closed q) h
  rintro _ ⟨G,hG,rfl⟩
  change MvPolynomial.eval (read (put G)) q = 0
  rw [read_put]
  exact hz G hG

theorem recover_closure (h : b ∈ closure (put '' graphs p)) (hg : Good (read b)) :
    ∃ G : Family k, state G 0 = read b ∧ Together G ∧ Vanishes p G := by
  have hw (i : Fin k) : wedge (A (read b) i) (B (read b) i) = 0 := by
    let L (j : Fin 2) : MvPolynomial (Index k) ℂ := MvPolynomial.X (i,.inr (.inl (j,0)))
    let R (j : Fin 2) : MvPolynomial (Index k) ℂ := MvPolynomial.X (i,.inr (.inr (j,0)))
    let q := L 0 * R 1 - L 1 * R 0
    have he (u : Seed k) : MvPolynomial.eval u q = wedge (A u i) (B u i) := by simp [q,L,R,wedge,A,B]
    rw [←he]
    apply on_closure h
    intro G _
    rw [he,A_state,B_state]
    exact (G i).eqn.self_of_nhds
  obtain ⟨G,he⟩ := recover hg (fun i => off i b) hw
  refine ⟨G,he,fun i j => ?_,?_⟩
  · let q : MvPolynomial (Index k) ℂ := MvPolynomial.X (i,.inl 0) - MvPolynomial.X (j,.inl 0)
    have ht (H : Family k) : MvPolynomial.eval (state H 0) q = 0 ↔ (H i).x = (H j).x := by
      simp only [q,map_sub,MvPolynomial.eval_X,sub_eq_zero]
      change x (state H 0) i = x (state H 0) j ↔ _
      simp
    rw [←ht,he]
    exact on_closure h _ (fun H hH => (ht H).mpr (hH.1 _ _))
  obtain ⟨q,hq⟩ := polynomial_tests p
  rw [hq,he]
  exact fun n => on_closure h _ (fun H hH => (hq H).mp hH.2.1 n)

end Seed
end
end ZilberPink.Legendre.HeckeExcess
