import ZilberPink.AAICompletion
import ZilberPink.Energy.Transport

/-!
# Finite quotients of the kernel of a split extension

Every homomorphism from the finitely generated kernel to
a finite group can be read from a finite permutation
representation of the whole group. The permutations act
on translates of homomorphisms.
-/

namespace ZilberPink.Trace

open Set Function
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]

structure SplitExact (i : N →* E) (p : E →* B) (s : B →* E) : Prop where
  faithful : Injective i
  exact_range : i.range = p.ker
  split : RightInverse s p

namespace SplitExact

variable {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)

include D in
theorem trivial (n : N) : p (i n) = 1 := D.exact_range.le ⟨n,rfl⟩

include D in
theorem exists_shift (g : E) (n : N) : ∃ t, i t = (s (p g))⁻¹ * i n * g := by
  apply D.exact_range.ge
  change p ((s (p g))⁻¹ * i n * g) = 1
  rw [map_mul,map_mul,map_inv,D.split,D.trivial,mul_one,inv_mul_cancel]

def shift (g : E) (n : N) : N := (D.exists_shift g n).choose

theorem shift_spec (g : E) (n : N) : i (D.shift g n) = (s (p g))⁻¹ * i n * g :=
  (D.exists_shift g n).choose_spec

theorem shift_one (n : N) : D.shift 1 n = n := by
  apply D.faithful
  simp [D.shift_spec]

theorem shift_mul (g h : E) (n : N) : D.shift (g*h) n = D.shift h (D.shift g n) := by
  apply D.faithful
  simp only [D.shift_spec,map_mul,mul_inv_rev,mul_assoc]

theorem shift_left (g : E) (a b : N) : D.shift g (a*b) = D.shift g a * (D.shift g 1)⁻¹ * D.shift g b := by
  apply D.faithful
  simp only [map_mul,map_inv,D.shift_spec,map_one]
  group

theorem shift_fiber (n : N) : D.shift (i n) 1 = n := by
  apply D.faithful
  simp [D.shift_spec,D.trivial]

variable {F : Type} [Group F]

private def Translates (N F : Type) [Group N] [Group F] :=
  {u : N → F // ∀ a b, u (a*b) = u a * (u 1)⁻¹ * u b}

private def linearPart (u : Translates N F) : N →* F where
  toFun n := (u.val 1)⁻¹ * u.val n
  map_one' := inv_mul_cancel _
  map_mul' a b := by rw [u.property]; simp only [mul_assoc]

private theorem finite_translates [Finite F] (hf : Group.FG N) : Finite (Translates N F) := by
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp hf
  have h := Energy.finite_homs_with_values S hs hS (univ : Set F) finite_univ
  haveI : Finite (N →* F) := finite_univ_iff.mp (h.subset (fun _ _ _ => mem_univ _))
  refine Finite.of_injective (fun u : Translates N F => (linearPart u,u.val 1)) fun a b hab => ?_
  apply Subtype.ext
  funext n
  have h₁ : a.val 1 = b.val 1 := congrArg Prod.snd hab
  have h₂ : (a.val 1)⁻¹ * a.val n = (b.val 1)⁻¹ * b.val n := DFunLike.congr_fun (congrArg Prod.fst hab) n
  rw [h₁] at h₂
  exact mul_left_cancel h₂

private def move (g : E) (u : Translates N F) : Translates N F := by
  refine ⟨u.val ∘ D.shift g,fun a b => ?_⟩
  have he (t : N) : u.val t = u.val 1 * linearPart u t := (mul_inv_cancel_left _ _).symm
  simp only [comp_apply,D.shift_left]
  rw [he (D.shift g a * (D.shift g 1)⁻¹ * D.shift g b),map_mul,map_mul,map_inv,
    he (D.shift g a),he (D.shift g 1),he (D.shift g b)]
  group

@[implicit_reducible] private def action : MulAction E (Translates N F) where
  smul := D.move
  one_smul u := Subtype.ext (funext fun t => congrArg u.val (D.shift_one t))
  mul_smul g h u := Subtype.ext (funext fun t => congrArg u.val (D.shift_mul g h t))

include D in
theorem finite_detection [Finite F] (hf : Group.FG N) (f : N →* F) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (g : E →* G) (v : G → F), ∀ n, v (g (i n)) = f n := by
  haveI := finite_translates (F := F) hf
  letI := D.action (F := F)
  let u : Translates N F := ⟨f,fun a b => by simp⟩
  let G := Equiv.Perm (Translates N F)
  exact ⟨G,inferInstance,inferInstance,MulAction.toPermHom E _,fun t => (t u).val 1,
    fun n => congrArg f (D.shift_fiber n)⟩

end SplitExact
end
end ZilberPink.Trace
