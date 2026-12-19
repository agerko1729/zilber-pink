import ZilberPink.FrickePath
import ZilberPink.FrickeStrips
import ZilberPink.InertiaMeridian

/-!
# A generating pair on the thrice punctured sphere

One generator goes around one, the other around zero. Their
product goes around both punctures in the positive affine orientation.
-/

namespace ZilberPink.Fricke

open Set PathCover Energy.Hermitian Energy.Cut
noncomputable section

open RiemannCover RiemannCover.Inertia

private theorem in_zero : finiteEnd 0 1 ⊆ punctured points := by
  intro z hz hn
  change z ∈ points at hn
  rcases (by simpa [points] using hn : z = 0 ∨ z = 1) with rfl | rfl <;> norm_num [finiteEnd] at hz

private theorem in_one : finiteEnd 1 1 ⊆ punctured points := by
  intro z hz hn
  change z ∈ points at hn
  rcases (by simpa [points] using hn : z = 0 ∨ z = 1) with rfl | rfl <;> norm_num [finiteEnd] at hz

private theorem in_outer : infinityEnd 1 ⊆ punctured points := by
  intro z hz hn
  change z ∈ points at hn
  rcases (by simpa [points] using hn : z = 0 ∨ z = 1) with rfl | rfl <;> norm_num [infinityEnd] at hz

theorem generators (z : punctured points) :
    ∃ a b : Loops z, Meridian (some 1) a ∧ Meridian (some 0) b ∧ Meridian none (a*b) ∧
      Subgroup.closure ({a,b} : Set (Loops z)) = ⊤ := by
  let X := puncturedCover points z
  have hd := punctured_rightDeck points z
  letI := punctured_simplyConnected points z
  obtain ⟨S,T,m,r,hs,ht,hl,hm,hr,hgen⟩ := strips hd rfl
  have h₁ : PeripheralLoop X 1 (1/2) (r*m⁻¹) :=
    circle_label (p := 1) hd hs ht (by norm_num)
      (fun t => in_one (around_finite (by norm_num) (by norm_num) t))
      (fun u hu => hm u (by linarith) (by linarith)) (fun u hu => hr u (by linarith))
  have h₂ : PeripheralLoop X 0 (1/2) (m*1⁻¹) :=
    circle_label (p := 0) hd hs ht (by norm_num)
      (fun t => in_zero (around_finite (by norm_num) (by norm_num) t))
      (fun u hu => hl u (by linarith)) (fun u hu => hm u (by linarith) (by linarith))
  have h₃ : PeripheralLoop X 0 2 (r*1⁻¹) :=
    circle_label (p := 0) hd hs ht (by norm_num)
      (fun t => in_outer (around_infinity (by norm_num) (by norm_num) t))
      (fun u hu => hl u (by linarith)) (fun u hu => hr u (by linarith))
  refine ⟨r*m⁻¹,m,⟨1,1/2,by norm_num,by norm_num,in_one,h₁⟩,
    ⟨1,1/2,by norm_num,by norm_num,in_zero,by simpa using h₂⟩,
    ⟨1,2,by norm_num,by norm_num,in_outer,by simpa using h₃⟩,hgen⟩

end
end ZilberPink.Fricke
