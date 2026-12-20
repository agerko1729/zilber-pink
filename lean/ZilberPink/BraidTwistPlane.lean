import ZilberPink.LegendreShears
import ZilberPink.CharacterChange
import ZilberPink.MTPullback

/-! A two-sheeted polynomial map with four rational punctures and a Legendre variation. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def sites : Finset ℂ := {0,1/2,2,5/2}

def param (z : ℂ) := z * (5/2 - z)

theorem off (z : ℂ) : z ∉ sites ↔ param z ∉ twice := by
  have h : param z - 1 = -(z - 1/2) * (z - 2) := by unfold param; ring
  simp only [sites,twice,Finset.mem_insert,Finset.mem_singleton]
  rw [←sub_eq_zero (a:=param z) (b:=1),h]
  simp only [param,mul_eq_zero,neg_eq_zero,sub_eq_zero]
  rw [eq_comm (a:=5/2) (b:=z)]
  tauto

def flip (z : ℂ) := 5/2 - z

@[simp] theorem param_flip (z : ℂ) : param (flip z) = param z := by unfold param flip; ring

def fold (x : AffineLine.Space sites) : AffineLine.Space twice :=
  of (param (coord x)) ((off _).mp (coord_notMem x))

theorem regular : (model sites).RegularInCharts (model twice) fold := by
  let p : Fin 2 → MvPolynomial (Fin 2) ℂ := ![1,MvPolynomial.X 1 * (MvPolynomial.C (5/2) - MvPolynomial.X 1)]
  refine fun _ => ⟨univ,0,0,p,fun _ => 1,isOpen_univ,mem_univ _,fun x _ => ⟨by simp,by simp,?_⟩⟩
  intro i
  fin_cases i <;> simp [fold,p,param]

def system := usual.variation.pullback regular

abbrev Surface := punctured sites

def base : Surface := ⟨1,by norm_num [Surface,punctured,sites]⟩

def mirror : C(Surface,Surface) where
  toFun z := ⟨flip z.val,(off _).mpr (by rw [param_flip]; exact (off _).mp z.property)⟩
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem param_im (z : ℂ) : (param z).im = z.im * (5/2 - 2*z.re) := by
  norm_num [param,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

theorem pos_factor {z : ℂ} (h : ‖z‖ ≤ 1) : 0 < 5/2 - 2*z.re := by
  linarith only [Complex.re_le_norm z,h]

end
end ZilberPink.BraidTwist
