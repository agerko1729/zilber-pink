import ZilberPink.FirstMonodromyGenerators
import ZilberPink.FirstMonodromySlide
import ZilberPink.FirstMonodromyReturn

/-! Transfer of generating loops and equality of their continuation maps. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates PathCover Set Filter Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

theorem Generates.change {X Y : Plane} (e : Change X Y) {S : Set (Path X.w X.w)} (h : Generates S) :
    Generates (e.onPath '' S) := by
  let G := Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' (e.onPath '' S))
  have hh (g : X.G) : e.loops g ∈ G := by
    have hk : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [h];trivial
    induction hk using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨γ,hγ,rfl⟩ := ha
      rw [e.loops_apply]
      exact Submonoid.subset_closure ⟨_,mem_image_of_mem _ hγ,rfl⟩
    | one => rw [map_one]; exact G.one_mem
    | mul g k _ _ hg hk => rw [map_mul]; exact G.mul_mem hg hk
  apply top_unique
  intro g _
  obtain ⟨a,rfl⟩ := e.loops.surjective g
  exact hh a

theorem framedReturn_eq_of_path {r : ℕ} {D D' : Set ℂ} {x : D} {y : D'}
    {γ : Path x x} {η : Path y y} (h : ∀ t, (γ t).val = (η t).val)
    {Z : Type} (A : Z × ℂ → Mat r) (L : Z → Mat r) :
    framedReturn A γ L = framedReturn A η L := by
  funext a
  have he : Along (LinearAt (fun t => A (a,t))) γ = Along (LinearAt (fun t => A (a,t))) η := by
    funext f
    simp only [Along,h]
  unfold framedReturn returnMatrix
  rw [he]

variable {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)}

/-- The very same complex-valued paths generate the new based fundamental group. -/
def MovingTests (P' : Finset ℂ) (x : punctured P) (S : Set (Path x x)) :=
  ∃ (y : punctured P') (f : Path x x → Path y y),
    y.val = x.val ∧ Generates (f '' S) ∧ ∀ γ ∈ S, ∀ t, (f γ t).val = (γ t).val

theorem MovingTests.mark {P' : Finset ℂ} (h : MovingTests P' x S) : x.val ∉ P' := by
  obtain ⟨y,_,he,_⟩ := h
  rw [← he]
  exact y.property

theorem Generates.moving {l : ℕ} (h : Generates S) (hs : S.Finite) {u : Fin l → ℂ}
    (hi : Function.Injective u) (he : Finset.univ.image u = P) :
    ∀ᶠ v in 𝓝 u, MovingTests (Finset.univ.image v) x S := by
  filter_upwards [slide_loops hi he x S hs] with v hv
  obtain ⟨y,e,hy,hg⟩ := hv
  exact ⟨y,e.onPath,hy.symm,h.change e,hg⟩

theorem exists_moving_tests {l : ℕ} (u : Fin l → ℂ) (hi : Function.Injective u)
    (he : Finset.univ.image u = P) (x : punctured P) :
    ∃ S : Set (Path x x), S.Finite ∧ ∀ᶠ v in 𝓝 u, MovingTests (Finset.univ.image v) x S := by
  obtain ⟨S,hs,h⟩ := exists_generating_loops P x
  exact ⟨S,hs,h.moving hs hi he⟩

end
end ZilberPink.Fuchsian.Infinitesimal
