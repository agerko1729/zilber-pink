import ZilberPink.RealCMConjugates
import ZilberPink.CuspBalanceGap

/-!
# A sequence of dominant samples in one conjugate of the equations
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ} {A : Set (Vec k)} {E : Set (Poly k)}

def Marked (A : Set (Vec k)) (E : Set (Poly k)) (σ : ℂ ≃+* ℂ) (j : Fin k) (m : ℕ) (x : Vec k) : Prop :=
  (∀ i, x i ∈ exceptional ∧ discIndex (x i) ≤ m) ∧ jInvariant (x j) = modulus m ∧
    jInvariant ∘ x ∈ conjugates A ∧ jInvariant ∘ x ∈ move σ (zeros E)

theorem marked_unbounded (h : (simultaneous A).Infinite) (ha : A ⊆ zeros E) :
    ∃ (σ : ℂ ≃+* ℂ) (j : Fin k), ∀ N : ℕ, ∃ m ≥ N, ∃ x, Marked A E σ j m x := by
  obtain ⟨U,hU,hv⟩ := finite_conjugates_at_algebraic E
  letI : Finite U := hU.to_subtype
  have ht (N : ℕ) : ∃ a : U × Fin k, ∃ m ≥ N, ∃ x, Marked A E a.1.val a.2 m x := by
    have hn : ∃ u ∈ simultaneous A, ∃ i, N ≤ discIndex (u i) := by
      by_contra! hm
      exact h ((Set.Finite.pi' (fun _ : Fin k => finite_discIndex N)).subset fun u hu i => ⟨hu.1 i,(hm u hu i).le⟩)
    obtain ⟨u,hu,i,hi⟩ := hn
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun l => discIndex (u l)) ⟨i,Finset.mem_univ _⟩
    obtain ⟨τ,hτ⟩ := conjugate_dominant (hu.1 j)
    let x := τ ∘ u
    have he : τ ∘ (jInvariant ∘ u) = jInvariant ∘ x := funext fun i => map_jInvariant τ _
    have hq : jInvariant ∘ x ∈ ⋃ σ ∈ U, move σ (zeros E) :=
      hv ⟨_,⟨ha hu.2,fun i => exceptional_j_algebraic (hu.1 i)⟩,τ,he⟩
    obtain ⟨σ,hσ,hx⟩ := mem_iUnion₂.mp hq
    refine ⟨(⟨σ,hσ⟩,j),discIndex (u j),hi.trans (hj i (Finset.mem_univ _)),x,?_,hτ,⟨_,hu.2,τ,he⟩,hx⟩
    exact fun i => ⟨exceptional_stable (hu.1 i) τ,(discIndex_stable (hu.1 i) τ).le.trans (hj i (Finset.mem_univ _))⟩
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a,hh⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (f:=(L : Filter ℕ)) ht)
  refine ⟨a.1.val,a.2,fun N => ?_⟩
  obtain ⟨n,hn,m,hm,x,hx⟩ := (((eventually_ge_atTop N).filter_mono hl).and hh).exists
  exact ⟨m,hn.trans hm,x,hx⟩
end
end ZilberPink.Legendre.RealCM
