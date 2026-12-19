import ZilberPink.CuspEquationsCounts
import ZilberPink.UniformClassPower

/-!
# Analytic equations for a discrete family of tested Hodge tensors
-/

namespace ZilberPink.Coordinates.JointCusp

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise
variable {k d r p q : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H : Vec k × Vec d → Mat r}

open WeightDescent WeightEstimate ComplexGerms
variable {F : Vec k × Vec d → Mat r} {I U : Type} [Fintype I]
    (v : U → I → Vec r) (L : U → (Vec k × Vec d) → Vec k → Prop)

def tupleTest (a : Fin r → ℤ) (H : Vec k × Vec d → Mat r) (x : Vec k × Vec d) (z : Vec k) :=
  ∃ u, (∀ i, v u i ∈ step a (H (z,x.2)) 0) ∧ L u x z

theorem Pencils.projection_test (h : Pencils 0 a Q H (fun i => exp (N i)))
    (hn : Logs N) (hF : Unwinds a H N F) (hk : 0 < k)
    (hv : Injective v) (K : ℕ) (hi : ∀ u i, Integral (v u i))
    (hb : ∀ u i, (pairing Q (v u i) (v u i)).re ≤ K)
    (ht : ∀ u b, ZerosAt {y : (Vec k × Vec d) × Vec k | L u y.1 y.2} (0,b))
    (hl : ∀ u x z t, (∀ i, (action N (-z)).mulVec (v u i) = (action N (-t)).mulVec (v u i)) →
      (L u x z ↔ L u x t)) :
    ∃ A : Set (Vec k × Vec d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, divisor x ≠ 0 →
      (tupleTest v L a H x (lifts x.1) → x ∈ A) ∧
      (x ∈ A → ∃ z, down z = x.1 ∧ tupleTest v L a H x z) := by
  classical
  obtain ⟨D⟩ := exists_chains (hn.rational_ray 1) (nilpotent_generator hn.commute hn.nilp _)
  have hg := h.grading hn hF (fun _ => zero_lt_one) D
  obtain ⟨C,S,hS⟩ := h.boundedOffsets hn hF hk K
  let T := {u | ∀ i, v u i ∈ S ∧ v u i ∈ D.level 0}
  have hT : T.Finite := ((Set.Finite.pi' (fun _ : I => S.finite_toSet)).preimage hv.injOn).subset
    (fun _ hh i => (hh i).1)
  letI := hT.fintype
  choose A hA ha using fun u : T => hg.tuple_test (p := 0) (by simp) hF (hi u.1)
    (fun i => (u.2 i).2) C (L u.1) (ht u.1) (hl u.1)
  refine ⟨⋃ u : T, A u,by simpa using ZerosAt.biUnion Finset.univ A (fun u _ => hA u),?_⟩
  filter_upwards [hS,lifts_large (C+1),eventually_all.mpr ha] with x hS ht ha hx
  let z := lifts x.1
  have hz : down z = x.1 := down_lifts (divisor_ne.mp hx)
  constructor
  · rintro ⟨u,hu,hL⟩
    have hf (i) := hS hx _ ⟨hi u i,hu i,hb u i⟩
    have hu' : u ∈ T := by
      intro i
      obtain ⟨hs,b,hb,he⟩ := hf i
      exact ⟨hs,h.level_of_offset hn D (hi u i) (ht hx) hb he⟩
    exact mem_iUnion.mpr ⟨⟨u,hu'⟩,(ha ⟨u,hu'⟩ z hz).1 hu (fun i => (hf i).2) hL⟩
  intro he
  obtain ⟨u,hu⟩ := mem_iUnion.mp he
  obtain ⟨b,hb,hL,hv⟩ := (ha u z hz).2 hu
  exact ⟨b,hb,u.val,hv,hL⟩

end
end ZilberPink.Coordinates.JointCusp
