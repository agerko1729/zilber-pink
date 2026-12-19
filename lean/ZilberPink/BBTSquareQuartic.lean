import ZilberPink.BBTSquareCurve

/-!
# Equation and parametrization of the shifted j-curve
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set Filter Function
open scoped Topology
noncomputable section

def u (p : Vec 2) := (p 0 + p 1) / 512
def v (p : Vec 2) := (p 0 - p 1) / 512
def c (p : Vec 2) := 2 * u p - 19
def e (p : Vec 2) := (v p)^2 - u p + 5
def quartic : Set (Vec 2) := {p | (c p)^2 - (u p - 5)*c p*e p + 2*(e p)^2 = 0}

def nodes : Set (Vec 2) := {p | (u p = 8 ∧ v p = 0) ∨ (u p = 19/2 ∧ (v p)^2 = 9/2)}

def pack (a b : ℂ) : Vec 2 := ![256*(a+b),256*(a-b)]

@[simp] theorem u_pack (a b : ℂ) : u (pack a b) = a := by simp [u,pack]; ring
@[simp] theorem v_pack (a b : ℂ) : v (pack a b) = b := by simp [v,pack]; ring
@[simp] theorem pack_uv (p : Vec 2) : pack (u p) (v p) = p := by
  funext i
  fin_cases i <;> simp [pack,u,v] <;> ring

theorem closed_quartic : IsClosed quartic := by
  unfold quartic c e u v
  exact isClosed_eq (by fun_prop) continuous_const

theorem nodes_subset : nodes ⊆ quartic := by
  rintro p (⟨hu,hv⟩ | ⟨hu,hv⟩) <;> norm_num [quartic,c,e,hu,hv]

def t (s : ℂ) := s^2 - 4
def U (s : ℂ) := t s + 5 + 2 / t s
def V (s : ℂ) := s * (t s - 1) / t s
def row (s : ℂ) := pack (U s) (V s)

variable {s : ℂ} {p : Vec 2}

theorem row_id (hs : t s ≠ 0) : (t s)^2 - (U s - 5)*t s + 2 = 0 ∧
    c (row s) = t s * e (row s) := by
  constructor
  · unfold U
    field_simp
    ring
  simp only [row,c,e,u_pack,v_pack,U,V]
  field_simp
  unfold t
  ring

theorem row_mem (hs : t s ≠ 0) : row s ∈ quartic := by
  obtain ⟨hp,he⟩ := row_id hs
  change (c (row s))^2 - (u (row s) - 5)*c (row s)*e (row s) + 2*(e (row s))^2 = 0
  rw [he,show u (row s) = U s from u_pack ..]
  linear_combination (e (row s))^2 * hp

theorem node_iff (hp : p ∈ quartic) : p ∈ nodes ↔ c p = e p := by
  constructor
  · rintro (⟨hu,hv⟩ | ⟨hu,hv⟩) <;> norm_num [c,e,hu,hv]
  intro he
  change (c p)^2 - (u p - 5)*c p*e p + 2*(e p)^2 = 0 at hp
  rw [← he] at hp
  have h : (u p - 8)*(c p)^2 = 0 := by linear_combination -hp
  rcases mul_eq_zero.mp h with hu | hc
  · have hu' := sub_eq_zero.mp hu
    left
    refine ⟨hu',?_⟩
    unfold c e at he
    rw [hu'] at he
    exact sq_eq_zero_iff.mp (by linear_combination -he)
  right
  have hc' : 2*u p - 19 = 0 := sq_eq_zero_iff.mp hc
  have hu : u p = 19/2 := by linear_combination hc'/2
  refine ⟨hu,?_⟩
  unfold c e at he
  rw [hu] at he
  linear_combination -he

def inv (p : Vec 2) := v p * c p / (c p - e p)

theorem inv_row (hs : t s ≠ 0) (hn : c (row s) ≠ e (row s)) : inv (row s) = s := by
  apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
  rw [(row_id hs).2,show v (row s) = V s from v_pack ..,V]
  field_simp

end
end ZilberPink.Legendre.ShiftPlane
