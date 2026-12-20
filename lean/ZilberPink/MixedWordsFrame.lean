import ZilberPink.MixedWordsPair
import ZilberPink.MDSubspace

/-!
# Orthogonal coordinate systems exchanged by the loop action
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix Set
noncomputable section

variable {r : ℕ}

def proj (E : ComplexEmbedding r 3) : Mat r := E.A*E.L

theorem proj_mul (E : ComplexEmbedding r 3) : proj E * proj E = proj E := by
  unfold proj
  rw [Matrix.mul_assoc,← Matrix.mul_assoc E.L,E.left_inv,Matrix.one_mul]

theorem preserves {E : ComplexEmbedding r 3} {T : Mat r}
    (h : T*proj E = proj E*T) : E.Preserves T := by
  have he := congrArg (fun M : Mat r => M*E.A) h
  simpa only [proj,Matrix.mul_assoc,E.left_inv,Matrix.mul_one,
    ComplexEmbedding.Preserves,ComplexEmbedding.l_apply] using he

structure Frames (G : Set (Mat r)) where
  E : ComplexEmbedding r 3
  F : ComplexEmbedding r 3
  sum : proj E + proj F = 1
  dichotomy : ∀ T ∈ G, T*proj E = proj E*T ∨ T*proj E = proj F*T
  left : ∀ T ∈ G, E.Preserves T → (E.l T).transpose*(E.l T) = 1
  right : ∀ T ∈ G, F.Preserves T → (F.l T).transpose*(F.l T) = 1

private theorem other {A B C D T : Mat r} (h : A+B=1) (k : C+D=1) (e : T*A=C*T) : T*B=D*T := by
  apply add_left_cancel (a:=T*A)
  rw [← mul_add,h,mul_one,e,← add_mul,k,one_mul]

private theorem odd_zero {T A B : Mat r} (h : A+B=1) (hi : A*A=A) (he : T*A=B*T) : (A*T).trace = 0 := by
  have hh : A*B = 0 := by
    apply add_left_cancel (a:=A*A)
    rw [← mul_add,h,mul_one,hi,add_zero]
  calc
    (A*T).trace = (A*(A*T)).trace := by rw [← mul_assoc,hi]
    _ = 0 := by rw [trace_mul_comm,mul_assoc,he,← mul_assoc,hh,zero_mul,trace_zero]

variable {G : Set (Mat r)} (D : Frames G) {X : Type*} [Group X] (ρ : X →* Mat r)

def Frames.preserve : Subgroup X where
  carrier := {g | ρ g*proj D.E=proj D.E*ρ g}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ρ (x*y)*proj D.E=proj D.E*ρ (x*y)
    rw [map_mul,mul_assoc,hy,← mul_assoc,hx,mul_assoc]
  inv_mem' {x} hx := by
    have h : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel,map_one]
    have k : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel,map_one]
    change ρ x⁻¹*proj D.E=proj D.E*ρ x⁻¹
    conv_lhs => rw [← mul_one (proj D.E),← k,← mul_assoc (proj D.E),← hx,← mul_assoc,← mul_assoc,h,one_mul]

private def side (E : ComplexEmbedding r 3) (S : Subgroup X)
    (he : ∀ g ∈ S, E.Preserves (ρ g)) (ho : ∀ g ∈ S, (E.l (ρ g)).transpose * E.l (ρ g) = 1) :
    Side S where
  M g := E.l (ρ g)
  one := by rw [map_one,ComplexEmbedding.l_one]
  mul x _ y hy := by rw [map_mul,ComplexEmbedding.l_mul _ _ (he y hy)]
  orth := ho

def Frames.action (hm : ∀ g, ρ g ∈ G) : PairAction ρ := by
  let S := D.preserve ρ
  have hf : proj D.F + proj D.E = 1 := (add_comm _ _).trans D.sum
  have hs (g) (hg : g ∉ S) : ρ g * proj D.E = proj D.F * ρ g :=
    (D.dichotomy _ (hm g)).resolve_left hg
  have ht (g) (hg : g ∉ S) : ρ g * proj D.F = proj D.E * ρ g :=
    other D.sum hf (hs g hg)
  have hl (g) (hg : g ∈ S) : D.E.Preserves (ρ g) := preserves hg
  have hr (g) (hg : g ∈ S) : D.F.Preserves (ρ g) := preserves (other D.sum D.sum hg)
  let L := side ρ D.E S hl fun g hg => D.left _ (hm g) (hl g hg)
  let R := side ρ D.F S hr fun g hg => D.right _ (hm g) (hr g hg)
  have hd (g) : (ρ g).trace = (proj D.E * ρ g).trace + (proj D.F * ρ g).trace := by
    rw [← trace_add,← add_mul,D.sum,one_mul]
  refine ⟨S,?_,L,R,?_,?_⟩
  · intro x hx y hy
    change ρ (x*y)*proj D.E=proj D.E*ρ (x*y)
    rw [map_mul,mul_assoc,hs y hy,← mul_assoc,ht x hx,mul_assoc]
  · intro g _
    have he (E : ComplexEmbedding r 3) : (proj E*ρ g).trace = (E.l (ρ g)).trace := by
      rw [proj,Matrix.mul_assoc,Matrix.trace_mul_comm,ComplexEmbedding.l_apply]
    exact (hd g).trans (congrArg₂ (· + ·) (he D.E) (he D.F))
  intro g hg
  rw [hd,odd_zero D.sum (proj_mul _) (hs g hg),odd_zero hf (proj_mul _) (ht g hg),add_zero]

end
end ZilberPink.Fuchsian.MixedWords
