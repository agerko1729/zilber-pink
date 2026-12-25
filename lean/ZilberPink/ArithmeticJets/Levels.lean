import ZilberPink.ArithmeticFrameMonomials
import ZilberPink.RiemannArithmeticNatural
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Module
import ZilberPink.ArithmeticJets.Radius
import ZilberPink.ArithmeticFrameExistence

/-!
# Taylor bounds for a dyadic monodromy image

Pass to the quotient modulo two and then through a tower of
quadratic steps. The logarithmic radius loss is linear in the level.
-/

namespace ZilberPink.ArithmeticFrame

open Function RiemannCover PathCover
variable {P : Finset ℂ} {m n : ℕ} {M : Model P m} {N : Model P n} {z : punctured P}
  {G H : Type} [Group G] [Group H]

/-- Compatible quotients at two marked fibers give an equivariant map
of the covers. Only the source needs to be path connected. -/
theorem Deck.compatible [PathConnectedSpace M.Ω] (D : Deck M G) (D' : Deck N H)
    (x : M.layer z) (x' : N.layer z) (r : G →* H) (ρ : Loops z →* G) (hs : Surjective ρ)
    (hx : ∀ a, (M.permutes z a x).val = D.act (ρ a)⁻¹ x.val)
    (hx' : ∀ a, (N.permutes z a x').val = D'.act (r (ρ a))⁻¹ x'.val) :
    ∃ p : Arrow M N, p.map x.val = x'.val ∧ ∀ g y, p.map (D.act g y) = D'.act (r g) (p.map y) := by
  obtain ⟨p,hp⟩ := Arrow.exists_of_loop_le x x' (by
    intro a ha
    have h : (ρ a)⁻¹ = 1 := D.free _ _ ((hx a).symm.trans (congrArg Subtype.val ha))
    apply Subtype.ext
    rw [hx',← map_inv,h,map_one]
    exact D'.one _)
  have he : p.map x.val = x'.val := congrArg Subtype.val hp
  refine ⟨p,he,fun g => ?_⟩
  suffices p.map ∘ D.act g = D'.act (r g) ∘ p.map from congrFun this
  apply N.S.cover.eq_of_comp_eq (p.continuous.comp (D.arrow g).continuous)
    ((D'.arrow (r g)).continuous.comp p.continuous) _ x.val
  · obtain ⟨a,ha⟩ := hs g⁻¹
    have h := congrArg Subtype.val (p.natural (Trace.eta _ a) x)
    rw [M.turn_eta,N.turn_eta,hp,hx'] at h
    change p.map (M.permutes z a x).val = _ at h
    rwa [hx,ha,inv_inv,map_inv,inv_inv,← he] at h
  funext y
  simp only [comp_apply,p.proj,(D.arrow g).proj,(D'.arrow (r g)).proj]

end ZilberPink.ArithmeticFrame

namespace ZilberPink.ArithmeticFrame
open Function RiemannCover PathCover
variable {P : Finset ℂ} {m : ℕ} {M : Model P m} {z : punctured P}
  {G : Type} [Group G]

/-- The monodromy at a chosen lift of a connected normal cover
is the right action of a quotient of the fundamental group. -/
theorem Deck.marked [PathConnectedSpace M.Ω] (D : Deck M G) (x : M.layer z) :
    ∃ ρ : Loops z →* G, Surjective ρ ∧
      ∀ a, (M.permutes z a x).val = D.act (ρ a)⁻¹ x.val := by
  have hi : Injective (fun g => D.act g x.val) := by
    intro g h he
    apply inv_mul_eq_one.mp
    apply D.free (g⁻¹ * h) x.val
    change (D.arrow g).map _ = (D.arrow h).map _ at he
    rw [D.mul,← he,← D.mul,inv_mul_cancel,D.one]
  choose f hf using fun a : Loops z =>
    D.transitive x.val (M.permutes z a x).val (x.property.trans (M.permutes z a x).property.symm)
  have hf' (a) : (D.arrow (f a)).layer x = M.permutes z a x := Subtype.ext (hf a)
  have ho : f 1 = 1 := hi (by
    change (D.arrow (f 1)).map _ = (D.arrow 1).map _
    rw [hf,D.one,map_one]
    rfl)
  have hm (a b) : f (a*b) = f b * f a := hi (by
    change (D.arrow (f (a*b))).map _ = (D.arrow (f b * f a)).map _
    rw [hf,D.mul,hf,map_mul,Equiv.Perm.mul_apply]
    have h := (D.arrow (f b)).natural (Trace.eta _ a) x
    rw [M.turn_eta,hf'] at h
    exact congrArg Subtype.val h.symm)
  let ρ : Loops z →* G :=
    { toFun := fun a => (f a)⁻¹
      map_one' := by rw [ho,inv_one]
      map_mul' := fun a b => by rw [hm,mul_inv_rev] }
  refine ⟨ρ,fun g => ?_,fun a => ?_⟩
  · obtain ⟨a,ha⟩ := M.permutes_reaches z (u := x) (v := (D.arrow g⁻¹).layer x)
      (PathConnectedSpace.joined _ _)
    refine ⟨a,?_⟩
    change (f a)⁻¹ = g
    rw [hi ((hf a).trans (congrArg Subtype.val ha)),inv_inv]
  change _ = (D.arrow (f a)⁻¹⁻¹).map _
  rw [inv_inv,hf]

end ZilberPink.ArithmeticFrame

/-! # Size of a dyadic congruence kernel -/

namespace ZilberPink.ArithmeticFrame

noncomputable section

variable {m : ℕ} {I G : Type} [Fintype I] [DecidableEq I] [Group G]

def modTwo (hm : 0 < m) : ZMod (2^m) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 hm.ne') _

private theorem even_entry (hm : 0 < m) {x : ZMod (2^m)} (hx : modTwo hm x = 0) :
    ∃ y, x = 2*y := by
  rw [← ZMod.natCast_zmod_val x, map_natCast] at hx
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x,hk,Nat.cast_mul,Nat.cast_ofNat]⟩

private theorem even_power (A : Matrix I I (ZMod (2^m))) (n : ℕ) :
    ∃ B : Matrix I I (ZMod (2^m)), (1 + (2 : ZMod (2^m)) • A)^(2^n) =
      1 + (2 : ZMod (2^m))^(n+1) • B := by
  induction n with
  | zero => exact ⟨A, by simp⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B + (2 : ZMod (2^m))^n • (B*B), ?_⟩
    rw [pow_succ,pow_mul,hB,pow_two]
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
    module

private theorem even_card (hm : 0 < m) :
    Nat.card (modTwo hm).toAddMonoidHom.ker = 2^(m-1) := by
  let f := (modTwo hm).toAddMonoidHom
  have hr : f.range = ⊤ := f.range_eq_top.mpr (ZMod.castHom_surjective (dvd_pow_self 2 hm.ne'))
  have h := f.ker.index_mul_card
  rw [AddSubgroup.index_ker,hr,AddSubgroup.card_top,
    Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card,
    Nat.card_eq_fintype_card (α:=ZMod (2^m)),ZMod.card] at h
  have he : 2^m = 2 * 2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  exact Nat.mul_left_cancel (by decide : 0 < 2) (h.trans he)

/-- On the image of a matrix representation, each entry of a
matrix reducing to the identity leaves at most `m-1` binary
digits free. Repeated squaring gives the 2-group property. -/
theorem kernel_card {H : Type} [Group H] (hm : 0 < m)
    (ρ : G →* Matrix I I (ZMod (2^m))) (hρ : Function.Injective ρ)
    (r : G →* H) (hr : ∀ x ∈ r.ker, (modTwo hm).mapMatrix (ρ x) = 1) :
    ∃ k ≤ (Fintype.card I)^2*(m-1), Nat.card r.ker = 2^k := by
  haveI : Finite G := Finite.of_injective ρ hρ
  have he (x : r.ker) (i j : I) : modTwo hm ((ρ x.val-1) i j) = 0 := by
    change ((modTwo hm).mapMatrix (ρ x.val - 1)) i j = 0
    rw [map_sub,map_one,hr x.val x.property,sub_self]
    rfl
  have hK : IsPGroup 2 r.ker := by
    intro x
    choose a ha using fun i j => even_entry hm (he x i j)
    let A : Matrix I I (ZMod (2^m)) := a
    have hm' : ρ x.val = 1 + (2 : ZMod (2^m)) • A :=
      sub_eq_iff_eq_add'.mp (Matrix.ext ha)
    obtain ⟨B,hB⟩ := even_power A m
    have hz : (2 : ZMod (2^m))^m = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)
    refine ⟨m,Subtype.ext (hρ ?_)⟩
    change ρ (x.val^(2^m)) = ρ 1
    rw [map_pow,map_one,hm',hB,pow_succ,hz,zero_mul,zero_smul,add_zero]
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hK
  let f (x : r.ker) (i j : I) : (modTwo hm).toAddMonoidHom.ker := ⟨(ρ x.val-1) i j,he x i j⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply hρ
    have h' : ρ x.val - 1 = ρ y.val - 1 := Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrFun h i) j)
    exact sub_left_inj.mp h'
  have h := Nat.card_le_card_of_injective f hi
  rw [hk,Nat.card_fun,Nat.card_fun,even_card hm,Nat.card_eq_fintype_card (α:=I),
    ← pow_mul,← pow_mul,← pow_two,mul_comm] at h
  exact ⟨k,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h,hk⟩

end
end ZilberPink.ArithmeticFrame

namespace ZilberPink.ArithmeticFrame.JetBound
open RiemannCover PathCover Function
noncomputable section
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

/-- Realize the quotient as a marked arithmetic cover. The image of
the reduction can be a proper subgroup of the target. -/
theorem quotient_radius (D : Deck M G) (h : M.IsArithmetic)
    (hP : ∀ z ∈ P, IsAlgebraic ℚ z) (hT : ∀ z ∈ T, IsAlgebraic ℚ z)
    (r : G →* H) {k : ℕ} (hk : Nat.card r.ker = 2^k) :
    Radius M T ((Nat.card H)^3 * 4^k) := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local M.S.cover.isLocalHomeomorph
  letI : PathConnectedSpace M.Ω := PathConnectedSpace.of_locPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty M.Ω)
  let z : M.layer (M.π x) := ⟨x,rfl⟩
  obtain ⟨ρ,hs,he⟩ := D.marked z
  let b := r.rangeRestrict
  have hker : b.ker = r.ker := by
    ext g
    change b g = 1 ↔ r g = 1
    rw [Subtype.ext_iff]
    rfl
  obtain ⟨l,N,h',D',y,A,hN,_,hy,_⟩ := exists_normal_frame hP (b.comp ρ)
    (r.rangeRestrict_surjective.comp hs)
  haveI := hN
  obtain ⟨p,_,hp⟩ := D.compatible D' z y b ρ hs he hy
  have H := radius_extension D h A p b hp (hker.symm ▸ hk) hT
  exact H.mono (mul_dvd_mul_right (pow_dvd_pow_of_dvd r.range.card_subgroup_dvd_card 3) _)

/-- The low-level factor depends only on the matrix rank. -/
def levelCost (d m : ℕ) : ℕ := (Nat.card (Matrix (Fin d) (Fin d) (ZMod 2))ˣ)^3 * 4^(d^2*(m-1))

theorem levelCost_pos (d m : ℕ) : 0 < levelCost d m :=
  mul_pos (pow_pos Nat.card_pos _) (pow_pos (by decide) _)

/-- The same local radius bound works for all marked dyadic
monodromy systems in the given rank. -/
theorem dyadic_radius (D : Deck M G) (h : M.IsArithmetic)
    (hP : ∀ z ∈ P, IsAlgebraic ℚ z) (hT : ∀ z ∈ T, IsAlgebraic ℚ z)
    {d m : ℕ} (hm : 0 < m) (a : G →* Matrix (Fin d) (Fin d) (ZMod (2^m))) (ha : Injective a) :
    Radius M T (levelCost d m) := by
  let b := ((modTwo hm).mapMatrix.toMonoidHom.comp a).toHomUnits
  obtain ⟨k,hk,hb⟩ := kernel_card hm a ha b (fun g hg => congrArg Units.val (show b g = 1 from hg))
  rw [Fintype.card_fin] at hk
  exact (quotient_radius D h hP hT b hb).mono (mul_dvd_mul_left _ (pow_dvd_pow 4 hk))

end
end ZilberPink.ArithmeticFrame.JetBound
