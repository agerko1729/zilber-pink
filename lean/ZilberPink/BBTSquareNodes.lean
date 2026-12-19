import ZilberPink.BBTSquareQuartic

/-!
# Three distinct attained j-values of the shifted singular locus
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set
noncomputable section

def d : ℂ := 3/2 * (Real.sqrt 2 : ℂ)

theorem d_sq : d^2 = 9/2 := by
  unfold d
  rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def diagonal : Vec 2 := pack 8 0
def plus : Vec 2 := pack (19/2) d
def minus : Vec 2 := pack (19/2) (-d)

theorem nodes_eq : nodes = {diagonal,plus,minus} := by
  ext p
  have hp (x y : ℂ) : p = pack x y ↔ u p = x ∧ v p = y :=
    ⟨fun he => by rw [he,u_pack,v_pack]; exact ⟨rfl,rfl⟩,fun he => by rw [← he.1,← he.2,pack_uv]⟩
  simp only [nodes,mem_setOf_eq,mem_insert_iff,mem_singleton_iff,diagonal,plus,minus,hp,
    ← d_sq,sq_eq_sq_iff_eq_or_eq_neg,and_or_left]

theorem ncard_nodes : nodes.ncard = 3 := by
  have hn : plus ≠ minus := by
    intro h
    have he := congrArg v h
    simp only [plus,minus,v_pack] at he
    have hh : d = 0 := by linear_combination he/2
    have ht := d_sq
    norm_num [hh] at ht
  have hp : diagonal ∉ ({plus,minus} : Set (Vec 2)) := by
    rintro (h | h) <;> have he := congrArg u h <;> norm_num [diagonal,plus,minus] at he
  rw [nodes_eq,ncard_insert_of_notMem hp,ncard_pair hn]

theorem diagonal_eq : diagonal = ![2048,2048] := by
  funext i
  fin_cases i <;> norm_num [diagonal,pack]

theorem offDiagonal {p : Vec 2} (h : p ∈ nodes) (hn : p ≠ diagonal) :
    p 0 + p 1 = 4864 ∧ (p 0 - 2432)^2 = 2*384^2 := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact (hn ((pack_uv p).symm.trans (congrArg₂ pack hu hv))).elim
  have he : p 0 = 256*(19/2+v p) := by
    have hh := congrFun (pack_uv p) 0
    rw [hu] at hh
    exact hh.symm
  constructor
  · unfold u at hu
    linear_combination 512*hu
  rw [he]
  linear_combination 256^2*hv

end
end ZilberPink.Legendre.ShiftPlane
