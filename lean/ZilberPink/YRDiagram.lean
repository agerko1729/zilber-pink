import ZilberPink.YRShear

/-!
# Detection by a filtered lifting diagram

A vector and the fixed nonzero vector of its reference
block lift together to a step in the upper vertex. The
shear test on that step forces the same scalar on both.
-/

namespace ZilberPink.PairedFlags

open Set

variable {K E Z Y T L L₀ : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T]
    [AddCommGroup L] [Module K L] [AddCommGroup L₀] [Module K L₀]

structure Diagram (K E Z Y T L L₀ : Type*) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T]
    [AddCommGroup L] [Module K L] [AddCommGroup L₀] [Module K L₀] where
  π : E →ₗ[K] Z
  q : Z →ₗ[K] Y
  j : T →ₗ[K] Y
  injective : Function.Injective j
  pair : T →ₗ[K] L × L₀

namespace Diagram

variable (G : Diagram K E Z Y T L L₀)

structure Operator (D : Module.End K L) (D₀ : Module.End K L₀) where
  top : Module.End K E
  middle : Module.End K Y
  sub : Module.End K T
  quotient : ∀ x, G.q (G.π (top x)) = middle (G.q (G.π x))
  inclusion : ∀ y, G.j (sub y) = middle (G.j y)
  pair : ∀ y, G.pair (sub y) = (D (G.pair y).1, D₀ (G.pair y).2)

def Lifts (F : Submodule K E) (v : L) (s : L₀) : Prop :=
  ∃ x ∈ F, ∃ y, G.q (G.π x) = G.j y ∧ G.pair y = (v,s)

theorem lifts_of_strict (F : Submodule K E) (F' : Submodule K Y) (F₁ : Submodule K T)
    (ht : F' ≤ F.map (G.q.comp G.π)) (hj : F₁ ≤ F'.comap G.j)
    {v : L} {s : L₀} (hv : (v,s) ∈ F₁.map G.pair) : G.Lifts F v s := by
  obtain ⟨y,hy,he⟩ := hv
  obtain ⟨x,hx,hf⟩ := ht (hj hy)
  exact ⟨x,hx,y,hf,he⟩

variable {G} {D : Module.End K L} {D₀ : Module.End K L₀} (A : G.Operator D D₀)

theorem Operator.fixes {F : Submodule K E} (hJ : ¬ G.π.ker ≤ F)
    (hD : PreservesShears G.π F A.top)
    {s : L₀} (hs : s ≠ 0) (h₀ : D₀ s = s) {v : L} (hv : G.Lifts F v s) : D v = v := by
  obtain ⟨x,hx,y,he,hp⟩ := hv
  obtain ⟨c,hc⟩ := eigen_mod_kernel G.π hJ hD hx
  have hy : A.sub y = c • y := by
    apply G.injective
    rw [A.inclusion, ← he, ← A.quotient, hc, map_smul, map_smul, he]
  have ha : (D v, s) = c • (v,s) := by
    have h := A.pair y
    rw [hy,map_smul,hp] at h
    exact (congrArg (Prod.mk (D v)) h₀.symm).trans h.symm
  have h₁ : c = 1 := by
    have h : s = c • s := congrArg Prod.snd ha
    exact smul_left_injective K hs (h.symm.trans (one_smul K s).symm)
  rw [h₁,one_smul] at ha
  exact congrArg Prod.fst ha

end Diagram
end ZilberPink.PairedFlags
