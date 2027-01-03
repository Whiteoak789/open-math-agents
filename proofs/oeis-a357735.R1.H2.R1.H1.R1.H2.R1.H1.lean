import OMAReductions.R_oeis_a357735_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a357735.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Extension of the certified range of A357735 (https://oeis.org/A357735) to 301 < n ≤ 602.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a357735.R1.H2.R1.H1.R1.H1.lean#L27-L355 (via LTS Wiki)
-- Credit: @sturdy4days (https://lefttosolve.com/r/140587)
-- Adapted here: regenerated data for the first 2073 terms and a predecessor table for the new range.

namespace A357735Range602

open OMA.S_oeis_a357735

private def indexTable : ℕ := 0x55a55b85555ca3c8562c655d09ca3d75d85776d2c728355e63409d99ca3e5c175e1bc85846a76e3972c845728400d55fa586357a809e42a99da68a3f8035c275775f57e1bd8df85903246b92f76f06e39818b2c91e34581da28553800e8bc56019ba595ad6364b77a986e09f61542b76599e4c9a6960aa406928045b75c30627587527605ea57f4d91be3088e03ca85a1a203329f46c9e493014e770aa306f5ef3990f418c7252ca6b31e469e4592af1db3a028696053904a00f94c8bd91e561a5219c9d6a5a7085ae8796375d04b85847aa12686f9700a093961632d42c13d76611f99f1764ca4efa6a51f60b369a419dc6931aa8054865b8a0d5c49800634de7593937531d67614d55eb0465804eb4da8331bf90c3098378e11033cb2e685b7a11a34960348c72a081146d8a89e51c393123114f7b27710eb0003480700b55f018539a82d0f591018d8477263f82cba606b48911e5a7d69f7c445a9422b030d1dc9053a16212878d696198d53a51404b0fb0108b294d83b8be3bf91f35d562555a5319619da4d9d779ca5b5507098e55af9a687a0846387d45d166d4b9a285856037aba881271078706c597156f0a170e93a49d6176d432e6bc42d59a13e3cf7674c312022b9a0a1a1771684cb4494f0916a6b3a85202ea60c78836a65aa428ea9dda7669467d1ab3ef80664b48785f5b9a20a0ea8f5c50219819ae0642104df85275a9993947a575492c1d75aa7625b44d629c5ec69b0479d358132a4ec1a74db0438344931c034590d88e30a98a8381938e266a10449a3cc1652e7a7385c9ab7a22991a488b49729603521d8c80382a117d812a0346e2398a92209e60c01c462d9327cd2328cb1509fa7b3a9977287f0ec03b0003e33494210715440b62a45f11b718674d39b11a82e1800f65fe91184d18e6288488157270183f94382cc089a61a066b541a8929bb1e625ea7e4716a016e7c512e45b7ea94323c2b131930e81a1dd95a9068ac3a266462240c28863d8d722396268498e1ef53b4a55159e904c5310fc7810115da8b30c394e25483c72c8bf4123c01c79200ac35e3815637d9556630a5402e19768e19e6afa4e9359d84d179d0e7a5c8d25517d070aa168e601d5b03419a723587b1160857e66395d67d58ce5d207a66e8994ba376a2915358627d60496a7ac07ea899fd1280e11083fe87128e6c67b69725e15700cc0a267270fa9c93b32349e2716187916d577532f44f6bd10e42e89d59b88213f0583d043d7685794c40ef12138e22c9009a14bea1b03e1781b216952c4cc27844a0004f1000917356a6c37a3a93e65215042eb2d160d64378934c36b24565b3b0a43a2d8eb4249de480a776ce6953dd67e0741ac4f63f040480715764c5474886fa86008e5ba136a210b9a0f6f3a9073b5c658a0222a79824fc9af9c20650d82115f44e00008532c475b28199a1ba39500b7a6a667558dd92d1891d88ba5ab86c7636085b57504d73c829d14c5ed72369c39e04891c9d487758296e32b11d4ed3671a8a0b4dc1d40448318352e449480f1c17b034618390e3f688f7c230b61f98b0f983935b19479a8e308266b60110556d49b6ba3cd2291669142e8658a743ed85da8d9ac8507a35a829a9d11a549188c191498a71297294036a0121e62b8c9a9703941f2a274b17e84b813436a049b946f12c23a8188aa40a2211ed9e777f0c172a1c537f62e68c9330e57ce01b2337e48cc8971519689fb3fc7b40caa9a26f77310c88043b0ed8fe03c52a0003543e42cf34a3ae4226cc07240254508c0b77392a59c05f22c21b8a6418786a74e14a39c87511ba0982f80d1817c00f77985ff6b89123eb84e9cf18f29262941d8499b78161eb72868a0198953fa26d4395282cd6ca08a9bea62148a077be6b69cd41b1e98935269bc7bc1e77ba25f261a7f7424722636a146316fa817c633a12f74445c9767eb47494415d23d2652b24ae31a6a330f50981b4651de5e595b1719078288ada833a39946657c862395540d33c28957463e1318d81cf2247469632bd68545e98f2f01f097853c0d04a67ed5166ea9ea47604d2f55329460fd3b978215f0120a65db23f8b46520c426794f6dc2552b483d2d672d4b08c067641331c3c18f71c86a59211f50ad31135f6e238250b5647137da81d557099631467a5580002f1e019861268f5e719faa06b095da4f5cd9361739d997d4d290979e8a50e882aa5d93f8d38af55254d7d1a8570b597a173a58e764801e9965b13273426679a821a2367ca87c54111762508625b7e795763a4a25d740f7d66ac8cf33e5d337307b28b66f78e89a5764bb275377640a2a3da1541335870d527e8da60572096b1d17ad61c07f226a8a48e9fe74812977c0e29651093513ff2bf87279528f6876c79ca7b74609734ab5e29915712ba0cd2f20a36d96731f27107fda9d97a93c59432453e49f3702720d26197797924a86d65917767ef3307f24505186be9f310f6ec42f33389e9ec59c7008834781407f505904f3d124a43e2f776945357a5344c53040f094812251b38f0ff22d8439013bb9a26c14bf784a1c92803f1611799f61b301416a66052d0a84cd1122795dd44b38a0002414f26ef0008b69182e0357654a6d43237b0c63aa8663e72695223365059512ec3b52d26de60e8a164425778a71c34d2b636c9ef24683f65c2dc3b12d8a4459fa2e72f8eca374254b29df7034818c2a78a486cf6786968863de41567f02907531e1ad47b4f73c33f15a34058f98081431581ca64d0945486a74897f86fb923861a3208f1f75bb05c1370afa2220a0ba313a100526f4361a9173373c6e45c73d458b3840231fc2a850d98324d4fd5669b08f09c37150664410d97dc2122025f581f4e12fa000559854a3b2c509b75c76c28263399b5c01bb46939645600ca577a7429a6780275657d8de03192e06d18a1e21d95378bb19a5ac4b686d6147644c86096915b60617515e94d83073c91a129e9e314daa25ee0f37246b269d2ae39f95f04994b91da519d57078785cf58312596f93832c13c11e1754ee51e3689db1a9485a0c97f4dd3921d54d40454ea83290b8361022e57a04958c68108a71c22307b10ea3470b418482c90f8463f7a5f890a7c7c394130c9046208d598c5130fa8b183a3be35c554195a4c79b54f8e49a50837d366ca27602a871066c456e70d49c6d36bb5993ce4c222aa191674489153a72e97876598e9a7567c3ee64a85ea1fa8e0209ad20f8519987a492b5a95b329b69a9d23291a604249234488d989192669499164a729aa29888a29521c03717ca0223821f0bf62c7cc8ca9f9a9887e03a3e24205432a31b674c11917f5fd84c627814017437088a054199ba25d47016d12d7e923b3188199598ab66340b63c2226831ee4a49e85307805d90c225372b4111c60ab3807d862f02d68d6ae9344d00e68d17cfa1501c3402341157e55d58cd07989837515227c96907d9fc0e03fd28d7b55e00cb671a9b32227079077444e10d89c88105743c5780ee38d8ff4bd03d1b152b2770000003553793e55032d064234b2443afa2c42347f6cd3dc0734f54031565466f908d1350b86f273a5892a64fb9c10d75f30002c32801b900aa658dc1888b986b60774f3c714b72239d91b87696d11c366a0a1d38302e380e7af1823f57c161e0f835a79908160056c6b92289136573eca8c84f5a79d0490190a70293a0062aa9641e74a84a4359b812b8174091ec77e72937e68b0e401a7e38969673fb0c926e10b43a8fd5293532ce3ad6cb40108b7389bf2c1a63869149874a0880c7bf7976b73ea9ce29141c9b61ea68989426c5276c99bd1477bd9cc1e85257bb7b9260741262462a8033974397547315c2644ad6a25084645e4170827a829937c795433b5731301ce7452bc45d2ef9770cf7ec6e94752f49453b815e0a523e6512666db2b32d54af67531b8f66a41f43106e150a71281c0984667ff1df6115e6a9f95c5cc17297c9088a482993e8ae54ca845963a46479953266662197c954062425a9564a140e6ab33d37228a78d57527463f3d91320d48d971f1d061b22548d74777b9643502be7946869c945f4aa9902b92f16d81f17fc97959353d36f0d17784a75907ee7f15179f26eb3329eb6ff4777f404e2492f645253330394751a0fe8423ba6c07839271609f501365f0a71115dc3892406ee8b52df6534310c58652683359503b46dd8a025671b2b59ee83e2db2d759e72ea364b17028c1a4767788541402831d47a3c25a28f81421c90936a67f7922a311f605b0ae2093120513607326e33d33831fb50c24c5658ef7144407db20181e2f9558a3a09a76b6325bf468455a5642880157c03006c1e15361994b56134c76900605e83061a09e2aa10f26b12ad95e94aa507065ce12493713b17451d9da48497e3914d34e990a10179f8c58a622f0e90b382b845a5ea7b9409038d45128b03bd553a4b54e9a47d2a26a866c370c6d25984c1a184473a67868e867b649a1e01f20e99792a5b26993280413439886681639a988921b17b2370be7cb9f887d3e15421b51185fc62601608741825c16c7e831795866263b6824a352f5d82524100aa7d702c6ad4cf8d0a1433f1145d407837427b07c0df28c5df67032178f44d89b05657738c4bc1b0276000378502641243a2b47e3db4f41556f81346f15884fa0d600027f0098db8b86063c672191a96c3651d22e27ae3f461d35908056b227656a8b5a648fa6f9ffa9574943412a40877d37d0e37e29660c810a8fc3523ac4007372c086887380b7963e92909b568826b6c81469cb5247b874046133897415b4ac5075e38269929535721cd2bb2ee0ce6e82f33b70a46506da2d46748f51f36e07110977fe610a9e5cb97b8a393d54b59564632521853f2594a06aa37178c2733d80d371e61a48c77a34f7939c84a92b86d77fb59236e77758f7f09f13316fe7f32484513025198416bf9269f465e1103886ed2de4308643343b389f71a9ed2da59da35701a468840274795a11410927f6a3005a2080507313d21fa24b8ee43f2002f8a3976a5be45442757b06b5354b44c605f3059e10f12ac94970512313a51c4833904e81008c422e0b2844a7a9025113bca4a9a3a256c26d14c044678567aa1d20d92969804098716288817a0bd9f73e01b45fb01541716b31666168152e2510a902b4cea1311307727a0de5de32044c05538b1af00050124247d4f36f76f04f90000088b73c59193642e13f335856a6555a5a6ea9443340737c7e10c78fb3ab73686780a3e89b426a14552373f33715a5068259521cc2ed6e73b664f2d38f46df09660f5ca8a254a6452172586a978b3d771d48b34e9c72b77fa36d58e9f06fd24730184092565d3872dd8633b27192d9a34a450265a0091a2f2077301f98ed1ffa385bd42606a4b305e9e02ab7041394824e78c30b1a79510a49a246d044567920c6979868870bc3df5fa41631568025002aa120760dd31f0541ae50047c6f64f80073c43633f25695a4a934067e08fa7358099b314473e1598241cb6e664e8f30955c95492166a83d648a9c67f958d6fc300924386862718a330250902061f81fe5bc06905d2aa1384e60b050fa2344420b9850bb5f931424fa110dc0534ff6f5006362568a927df7349b273d8236e58f25c82153d59c558c2ff3857170242051fd0682a94e550e4439845f824e0db4fe0055677de9b18228f12149c42fe7162040674e44425f70da0047dd8212132fd2034e35f60038202fc4e20022fb001000000

private def selectBit (b : ℕ) : ℕ :=
  let low := Nat.land b (Nat.xor b (Nat.sub b 1))
  Nat.mod (Nat.shiftRight indexTable (Nat.mul 12 (Nat.mod low 2741))) 4096

private def allowed (s m : ℕ) : Bool :=
  !(Nat.beq m s) && Nat.ble 2 (Nat.gcd m s)

private def reject (s : ℕ) : ℕ → ℕ → Bool
  | 0, b => Nat.beq b 0
  | k+1, b =>
    bif Nat.beq b 0 then true else
    let z := selectBit b
    !allowed s z && reject s k (Nat.xor b (Nat.pow 2 z))

private def smaller (u m : ℕ) : ℕ :=
  let r := Nat.sub (Nat.pow 2 m) 1
  Nat.xor r (Nat.land r u)

private def check (t v s u : ℕ) : List ℕ → Bool
  | [] => Nat.beq s t && Nat.beq u v
  | m :: ms =>
    !u.testBit m && allowed s m && reject s 929 (smaller u m) &&
      check t v (Nat.add m s) (Nat.lor u (Nat.pow 2 m)) ms

private theorem off (m s : ℕ) : Nat.beq m s = false ↔ m ≠ s := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private theorem allows (s m : ℕ) : allowed s m = true ↔ m ≠ s ∧ 1 < Nat.gcd m s := by
  rw [allowed, Bool.and_eq_true, Bool.not_eq_true', off, Nat.ble_eq]
  omega

private theorem excludes {s b z : ℕ} (k : ℕ) (h : reject s k b = true)
    (bit : b.testBit z = true) : allowed s z = false := by
  induction k generalizing b with
  | zero =>
    rw [reject, Nat.beq_eq] at h
    rw [h, Nat.zero_testBit] at bit
    contradiction
  | succ k ih =>
    have ne : b ≠ 0 := by rintro rfl; simp at bit
    have e : Nat.beq b 0 = false := (off _ _).mpr ne
    rw [reject, e] at h
    change (!allowed s (selectBit b) &&
      reject s k (b ^^^ 2 ^ selectBit b)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases eq : selectBit b = z
    · exact eq ▸ h.1
    exact ih h.2 (by rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne eq, bit]; rfl)

private def Verified (k s u : ℕ) : Prop :=
  (terms k).sum = s ∧ ∀ z, u.testBit z = false ↔ z ≠ 0 ∧ z ∉ terms k

private theorem extend {s u k t v : ℕ} (ms : List ℕ) (state : Verified k s u)
    (ok : check t v s u ms = true) : Verified (k + ms.length) t v := by
  induction ms generalizing k s u with
  | nil =>
    rw [check, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact state
  | cons m ms ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨free, yes⟩, skip⟩, tail⟩ := ok
    obtain ⟨total, mask⟩ := state
    let S := {j : ℕ | 0 < j ∧ j ∉ terms k ∧ j ≠ s ∧ 1 < Nat.gcd j s}
    have member : m ∈ S := by
      rw [mask] at free
      exact ⟨Nat.pos_of_ne_zero free.1, free.2, (allows s m).mp yes⟩
    have least : sInf S = m := by
      refine le_antisymm (Nat.sInf_le member) (Nat.le_of_not_gt fun lt => ?_)
      obtain ⟨pos, absent, diff, gcd⟩ := Nat.sInf_mem (show S.Nonempty from ⟨m, member⟩)
      have unseen := (mask _).mpr ⟨pos.ne', absent⟩
      have bt : (smaller u m).testBit (sInf S) = true := by
        change ((2 ^ m - 1) ^^^ ((2 ^ m - 1) &&& u) : ℕ).testBit (sInf S) = true
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
          decide_eq_true lt, unseen]
        rfl
      have no := excludes 929 skip bt
      have can : allowed s (sInf S) = true := (allows _ _).mpr ⟨diff, gcd⟩
      rw [can] at no
      contradiction
    have step : terms (k + 1) = m :: terms k := by
      rw [terms, OMA.S_oeis_a357735.next, total]
      exact congrArg (fun j => j :: terms k) least
    have updated : Verified (k+1) (m+s) (u ||| 2^m) := by
      refine ⟨by rw [step, List.sum_cons, total], ?_⟩
      intro z
      rw [step, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, mask,
        decide_eq_false_iff_not, List.mem_cons, not_or, eq_comm (a := m)]
      tauto
    rw [List.length_cons, show k + (ms.length + 1) = k + 1 + ms.length by omega]
    exact ih updated tail

private theorem lengthTerms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private theorem readAt {i k : ℕ} (hi : i < (terms k).length) :
    a (i+1) = (terms k).reverse.getD i 0 := by
  have grows (j : ℕ) (hj : i < (terms j).length) (d : ℕ) :
      (terms (j+d)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, terms, List.reverse_cons, List.getD_append]
      · exact ih
      · rw [List.length_reverse, lengthTerms]
        rw [lengthTerms] at hj
        omega
  rw [a, if_neg (by omega), Nat.add_sub_cancel]
  rw [← grows (i+1) (by rw [lengthTerms]; omega) k, Nat.add_comm, grows k hi]

private theorem occurs {m k : ℕ} (h : m ∈ terms k) : ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  refine ⟨i+1, Nat.succ_pos _, ?_⟩
  rw [readAt (k := k) (by simpa using hi), List.getD_eq_getElem _ _ hi]
  exact he

private theorem beginState : Verified 0 3 7 := by
  refine ⟨rfl, fun z => ?_⟩
  change (2^0 ||| (2^2 ||| 2^1) : ℕ).testBit z = false ↔ z ≠ 0 ∧ z ∉ [2, 1]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.mem_cons, not_or]
  simp
  omega

private theorem below {k s b m : ℕ} (ok : Verified k s b)
    (hm : m ∈ terms k) : b.testBit m = true := by
  by_contra h
  exact ((ok.2 m).mp (Bool.eq_false_iff.mpr h)).2 hm

private theorem present {k s b m : ℕ} (ok : Verified k s b) (pm : m ≠ 0)
    (bit : b.testBit m = true) : m ∈ terms k := by
  by_contra h
  have eq := (ok.2 m).mpr ⟨pm, h⟩
  rw [eq] at bit
  contradiction

private def batch122 : List ℕ :=
  [6, 3, 4, 8, 9, 11, 10, 12, 14, 5, 15, 16, 18, 20, 7,
   21, 13, 24, 27, 22, 26, 28, 23, 25, 30, 32, 33, 31, 34, 35,
   40, 44, 55, 36, 37, 39, 17, 42, 45, 38, 46, 48, 50, 19, 57,
   52, 41, 62, 43, 54, 56, 58, 60, 64, 51, 63, 66, 49, 70, 77,
   68, 69, 72, 75, 74, 76, 59, 86, 61, 78, 80, 29, 81, 82, 84,
   88, 90, 92, 91, 71, 65, 85, 94, 96, 95, 100, 105, 98, 67, 104,
   112, 119, 102, 106, 79, 87, 93, 99, 73, 146, 108, 111, 110, 114, 116,
   118, 120, 122, 115, 138, 136, 117, 123, 126, 129, 124, 128, 125, 130, 132]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step122 : check 7917 0x405177dfdd75dfdf7ffffffdf7fffffffffff 3 0x7 batch122 = true := by
  decide +kernel

private theorem stage122 : Verified 120 7917 0x405177dfdd75dfdf7ffffffdf7fffffffffff := by
  have h := extend batch122 beginState step122
  rwa [show 0 + batch122.length = 120 by decide +kernel] at h

private def batch242 : List ℕ :=
  [133, 134, 121, 135, 140, 141, 144, 145, 53, 147, 142, 148, 150, 152, 143,
   153, 154, 156, 158, 159, 155, 160, 161, 184, 162, 165, 164, 166, 168, 170,
   172, 171, 174, 177, 176, 175, 179, 178, 180, 169, 182, 183, 151, 97, 186,
   185, 190, 195, 188, 192, 194, 47, 189, 196, 131, 127, 187, 198, 209, 200,
   202, 201, 204, 173, 206, 208, 210, 212, 214, 216, 203, 232, 261, 205, 207,
   213, 215, 217, 113, 218, 220, 222, 224, 226, 225, 230, 221, 219, 228, 231,
   234, 236, 238, 237, 240, 243, 242, 244, 246, 248, 250, 249, 252, 253, 254,
   235, 245, 247, 260, 255, 256, 258, 262, 251, 259, 264, 266, 268, 270, 272]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step242 : check 31468 0x1557dfffd7dd77ff7ff5d7fdfff77dfdff5ffffffd75ffdf7ffffffffffffffffffff 7917 0x405177dfdd75dfdf7ffffffdf7fffffffffff batch242 = true := by
  decide +kernel

private theorem stage242 : Verified 240 31468 0x1557dfffd7dd77ff7ff5d7fdfff77dfdff5ffffffd75ffdf7ffffffffffffffffffff := by
  have h := extend batch242 stage122 step242
  rwa [show 120 + batch242.length = 240 by decide +kernel] at h

private def batch362 : List ℕ :=
  [274, 269, 273, 276, 265, 101, 163, 280, 227, 278, 282, 284, 267, 279, 285,
   288, 291, 239, 302, 241, 286, 287, 275, 290, 292, 294, 223, 346, 295, 296,
   89, 300, 299, 298, 263, 305, 297, 303, 304, 306, 301, 308, 315, 310, 312,
   289, 309, 314, 316, 318, 199, 229, 320, 322, 319, 109, 324, 326, 321, 327,
   328, 329, 325, 330, 332, 333, 335, 334, 336, 338, 340, 339, 342, 345, 344,
   348, 350, 352, 354, 356, 358, 360, 341, 139, 362, 343, 357, 364, 351, 157,
   355, 365, 366, 368, 363, 323, 317, 191, 369, 372, 374, 385, 370, 371, 375,
   376, 378, 380, 381, 384, 387, 382, 386, 388, 390, 392, 393, 396, 377, 394]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step362 : check 69138 0x175f77df7d7dd7fdf7fffd77ffdff5df7ffdfffffdfffff7ffddffdfff7fffdffdfffffff77ffff7ffffffffffffffffffff 31468 0x1557dfffd7dd77ff7ff5d7fdfff77dfdff5ffffffd75ffdf7ffffffffffffffffffff batch362 = true := by
  decide +kernel

private theorem stage362 : Verified 360 69138 0x175f77df7d7dd7fdf7fffd77ffdff5df7ffdfffffdfffff7ffddffdfff7fffdffdfffffff77ffff7ffffffffffffffffffff := by
  have h := extend batch362 stage242 step362
  rwa [show 240 + batch362.length = 360 by decide +kernel] at h

private def batch482 : List ℕ :=
  [167, 83, 361, 399, 398, 400, 402, 404, 406, 331, 405, 408, 410, 271, 403,
   412, 149, 447, 391, 395, 293, 411, 414, 416, 413, 420, 427, 418, 417, 407,
   422, 424, 426, 428, 430, 197, 419, 423, 415, 425, 429, 432, 434, 435, 440,
   444, 481, 436, 103, 515, 438, 441, 211, 442, 446, 448, 445, 450, 453, 452,
   454, 455, 468, 494, 473, 437, 451, 456, 458, 460, 459, 383, 462, 464, 466,
   465, 470, 475, 472, 433, 480, 469, 474, 476, 478, 482, 484, 483, 490, 471,
   477, 486, 485, 488, 492, 493, 137, 495, 500, 489, 496, 497, 498, 501, 349,
   505, 502, 504, 506, 508, 507, 510, 307, 512, 513, 516, 519, 514, 518, 520]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step482 : check 120886 0x1df5f77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffdfffffdfffffffffdffdffffffffffffffffff7ffffffffffffffffffffffffff 69138 0x175f77df7d7dd7fdf7fffd77ffdff5df7ffdfffffdfffff7ffddffdfff7fffdffdfffffff77ffff7ffffffffffffffffffff batch482 = true := by
  decide +kernel

private theorem stage482 : Verified 480 120886 0x1df5f77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffdfffffdfffffffffdffdffffffffffffffffff7ffffffffffffffffffffffffff := by
  have h := extend batch482 stage362 step482
  rwa [show 360 + batch482.length = 480 by decide +kernel] at h

private def batch602 : List ℕ :=
  [522, 511, 525, 524, 526, 528, 530, 532, 534, 107, 517, 527, 544, 561, 536,
   535, 533, 538, 540, 257, 509, 531, 537, 542, 546, 548, 550, 552, 539, 553,
   545, 555, 554, 543, 549, 529, 560, 558, 564, 567, 556, 562, 566, 568, 570,
   559, 565, 572, 551, 589, 431, 574, 573, 575, 580, 576, 579, 578, 582, 584,
   581, 583, 586, 588, 590, 592, 594, 595, 585, 591, 597, 596, 598, 487, 662,
   600, 547, 602, 401, 409, 603, 606, 605, 604, 608, 610, 609, 612, 615, 614,
   616, 618, 611, 193, 620, 463, 621, 622, 624, 601, 879, 626, 628, 630, 283,
   627, 632, 634, 397, 457, 636, 347, 629, 623, 637, 633, 639, 625, 635, 638]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step602 : check 187928 0x800000000000000000000000000000000000000000000000000000400000ff7ff5df7f7df7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffdfffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff 120886 0x1df5f77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffdfffffdfffffffffdffdffffffffffffffffff7ffffffffffffffffffffffffff batch602 = true := by
  decide +kernel

private theorem stage602 : Verified 600 187928 0x800000000000000000000000000000000000000000000000000000400000ff7ff5df7f7df7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffdfffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch602 stage482 step602
  rwa [show 480 + batch602.length = 600 by decide +kernel] at h

private def batch702 : List ℕ :=
  [640, 642, 644, 646, 645, 648, 651, 650, 649, 654, 657, 652, 656, 658, 655,
   660, 665, 664, 666, 663, 676, 669, 668, 670, 671, 682, 672, 675, 674, 678,
   680, 684, 686, 681, 687, 688, 679, 693, 690, 692, 694, 696, 698, 700, 702,
   421, 699, 697, 685, 695, 689, 704, 706, 631, 705, 667, 713, 708, 710, 711,
   599, 712, 707, 714, 721, 716, 715, 717, 718, 720, 703, 722, 741, 724, 725,
   754, 783, 726, 728, 617, 723, 729, 731, 730, 732, 734, 735, 736, 738, 744,
   677, 740, 742, 746, 748, 750, 739, 745, 752, 747]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step702 : check 257199 0x800000000000000000000000800000055f7ddf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffffffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff 187928 0x800000000000000000000000000000000000000000000000000000400000ff7ff5df7f7df7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffdfffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff batch702 = true := by
  decide +kernel

private theorem stage702 : Verified 700 257199 0x800000000000000000000000800000055f7ddf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffffffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch702 stage602 step702
  rwa [show 600 + batch702.length = 700 by decide +kernel] at h

private def batch802 : List ℕ :=
  [753, 756, 758, 760, 759, 755, 569, 461, 762, 764, 766, 749, 763, 577, 926,
   765, 768, 737, 770, 503, 771, 774, 775, 772, 776, 778, 780, 777, 767, 782,
   751, 373, 784, 785, 790, 786, 789, 499, 571, 788, 792, 794, 795, 798, 781,
   791, 801, 779, 817, 793, 806, 799, 796, 800, 607, 491, 802, 804, 808, 807,
   805, 810, 812, 813, 816, 814, 851, 277, 803, 815, 819, 818, 820, 822, 824,
   826, 828, 830, 832, 834, 833, 840, 847, 836, 835, 846, 825, 838, 831, 837,
   842, 844, 843, 181, 848, 849, 852, 845, 850, 854]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step802 : check 333794 0x4000000000008000005ffd7fd75ff5ffdff7ffddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7dffffdf7fffff7dfffdffff5ffffffffff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 257199 0x800000000000000000000000800000055f7ddf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffffffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff batch802 = true := by
  decide +kernel

private theorem stage802 : Verified 800 333794 0x4000000000008000005ffd7fd75ff5ffdff7ffddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7dffffdf7fffff7dfffdffff5ffffffffff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch802 stage702 step802
  rwa [show 700 + batch802.length = 800 by decide +kernel] at h

private def batch902 : List ℕ :=
  [856, 855, 858, 861, 860, 862, 864, 865, 870, 823, 866, 868, 869, 880, 874,
   867, 872, 841, 873, 876, 878, 875, 871, 882, 884, 886, 885, 890, 891, 888,
   889, 896, 902, 894, 895, 892, 719, 1018, 903, 898, 647, 1142, 913, 900, 904,
   897, 906, 909, 908, 910, 912, 901, 893, 914, 863, 443, 915, 918, 905, 916,
   920, 922, 917, 924, 931, 921, 925, 928, 930, 932, 934, 935, 940, 945, 936,
   938, 923, 927, 933, 367, 899, 939, 942, 944, 467, 950, 946, 989, 948, 951,
   954, 957, 952, 956, 958, 943, 966, 281, 960, 962]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step902 : check 422298 0x400000000000000000000000000000040000002000004575d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 333794 0x4000000000008000005ffd7fd75ff5ffdff7ffddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7dffffdf7fffff7dfffdffff5ffffffffff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch902 = true := by
  decide +kernel

private theorem stage902 : Verified 900 422298 0x400000000000000000000000000000040000002000004575d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch902 stage802 step902
  rwa [show 800 + batch902.length = 900 by decide +kernel] at h

private def batch1002 : List ℕ :=
  [809, 523, 955, 959, 963, 969, 727, 961, 964, 968, 970, 673, 643, 337, 949,
   972, 965, 975, 974, 976, 973, 980, 978, 981, 982, 761, 984, 987, 986, 988,
   979, 990, 1001, 985, 995, 992, 994, 993, 996, 999, 998, 1000, 1002, 1004, 1006,
   1005, 829, 1008, 1007, 1011, 1010, 1012, 1014, 1015, 1020, 1025, 1016, 1022, 1024, 701,
   683, 1017, 1023, 1026, 1027, 1106, 1029, 1028, 613, 1030, 1035, 1032, 1034, 811, 1214,
   1038, 1036, 1040, 1041, 1042, 1044, 1003, 1037, 1046, 1047, 1045, 1043, 1050, 1053, 1048,
   1052, 1054, 1055, 1056, 1059, 1058, 1057, 1060, 1065, 1062]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1002 : check 519682 0x400000000000000000400000000400000000025ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffdf7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdff7ffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 422298 0x400000000000000000000000000000040000002000004575d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1002 = true := by
  decide +kernel

private theorem stage1002 : Verified 1000 519682 0x400000000000000000400000000400000000025ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffdf7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdff7ffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1002 stage902 step1002
  rwa [show 900 + batch1002.length = 1000 by decide +kernel] at h

private def batch1102 : List ℕ :=
  [1064, 379, 1067, 1066, 1068, 1070, 1071, 1074, 1077, 1072, 1075, 1073, 1076, 1078, 1080,
   1081, 1104, 1085, 1082, 1083, 1086, 1079, 1084, 1088, 1090, 1089, 1092, 1095, 1094, 593,
   929, 1096, 1098, 1100, 1101, 1107, 1102, 1105, 1110, 1115, 1108, 1112, 1114, 1116, 1118,
   1120, 1122, 1124, 659, 1113, 1119, 1125, 1126, 359, 1128, 1127, 1130, 1132, 1111, 653,
   1134, 1135, 1099, 1136, 1087, 541, 1138, 1131, 1137, 1140, 1063, 1144, 1117, 1143, 1146,
   1149, 1148, 1150, 1152, 1154, 1139, 1156, 1121, 1141, 1155, 641, 953, 1158, 1160, 1162,
   1161, 1164, 1167, 1166, 1168, 1170, 1172, 1174, 1173, 1169]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1102 : check 626990 0x400000000077d75d75ffddf7ffdf7dd7ffffdfdff5ff7d7fd7ddffdf7f7df77ffff7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffdffffffffff7fffffff7fffff7dffffffffdffffffffff7ffffffdff7fffffffffffdffffffffdfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 519682 0x400000000000000000400000000400000000025ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffdf7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdff7ffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1102 = true := by
  decide +kernel

private theorem stage1102 : Verified 1100 626990 0x400000000077d75d75ffddf7ffdf7dd7ffffdfdff5ff7d7fd7ddffdf7f7df77ffff7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffdffffffffff7fffffff7fffff7dffffffffdffffffffff7ffffffdff7fffffffffffdffffffffdfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1102 stage1002 step1102
  rwa [show 1000 + batch1102.length = 1100 by decide +kernel] at h

private def batch1202 : List ℕ :=
  [1145, 1165, 1147, 1176, 1179, 1178, 1175, 1180, 1183, 353, 1157, 1182, 877, 1190, 1207,
   1184, 1186, 947, 1366, 1196, 1133, 1177, 1188, 1199, 991, 661, 1192, 1185, 1191, 1189,
   1230, 1271, 1194, 971, 1195, 1159, 1197, 1198, 1200, 1202, 1204, 1205, 521, 1203, 1206,
   1209, 967, 1216, 1235, 1208, 1210, 1211, 1212, 1215, 1218, 1220, 1222, 1219, 1221, 1224,
   1225, 1232, 1239, 1226, 1227, 1049, 1228, 1233, 233, 757, 311, 1234, 887, 1241, 1236,
   1238, 1240, 1242, 1244, 1245, 1009, 1246, 1248, 1250, 1252, 1243, 1251, 1254, 1256, 1097,
   1253, 1257, 1255, 1258, 1260, 1247, 1261, 1262, 1264, 1266]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1202 : check 742088 0x4000000000000000000000008577fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 626990 0x400000000077d75d75ffddf7ffdf7dd7ffffdfdff5ff7d7fd7ddffdf7f7df77ffff7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffdffffffffff7fffffff7fffff7dffffffffdffffffffff7ffffffdff7fffffffffffdffffffffdfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1202 = true := by
  decide +kernel

private theorem stage1202 : Verified 1200 742088 0x4000000000000000000000008577fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1202 stage1102 step1202
  rwa [show 1100 + batch1202.length = 1200 by decide +kernel] at h

private def batch1302 : List ℕ :=
  [1268, 1270, 1272, 1274, 1276, 1231, 1263, 1269, 1275, 1278, 1280, 1282, 1281, 1284, 1265,
   1286, 1288, 1285, 1287, 1290, 1267, 1292, 1293, 1294, 1296, 1298, 1299, 1302, 1300, 1295,
   1304, 1306, 1305, 1308, 1311, 1310, 1312, 1309, 1316, 1301, 1314, 1313, 1326, 1273, 1318,
   1317, 1320, 1323, 1322, 1324, 1315, 1325, 1328, 1330, 1329, 1332, 1335, 1333, 1376, 1331,
   1334, 1336, 1338, 1340, 1339, 1357, 1341, 1337, 1342, 557, 1345, 1344, 1346, 1348, 1347,
   1350, 1353, 1352, 1351, 1356, 1359, 1354, 1349, 1358, 1365, 1343, 1355, 1360, 1362, 1364,
   1368, 1370, 1372, 1371, 1374, 1377, 1378, 1379, 1375, 1380]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1302 : check 873520 0x1fdd75ffffffff7d7ff77df5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7ffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 742088 0x4000000000000000000000008577fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1302 = true := by
  decide +kernel

private theorem stage1302 : Verified 1300 873520 0x1fdd75ffffffff7d7ff77df5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7ffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1302 stage1202 step1302
  rwa [show 1200 + batch1302.length = 1300 by decide +kernel] at h

private def batch1402 : List ℕ :=
  [1382, 563, 1385, 1384, 1386, 1388, 1390, 1387, 1383, 1389, 1369, 1391, 691, 1392, 1394,
   733, 1403, 1297, 2073, 1395, 1400, 1398, 1401, 1396, 1402, 1404, 1393, 1407, 1406, 1408,
   1405, 1410, 1415, 1412, 1414, 1397, 1419, 1416, 1418, 1420, 1417, 1413, 1422, 1424, 1426,
   1425, 1428, 1363, 1430, 1431, 1434, 1411, 1421, 1435, 1432, 1436, 1438, 619, 1437, 1440,
   1442, 1444, 1443, 1446, 1449, 1441, 1452, 1445, 1448, 1450, 1454, 1456, 1455, 1458, 1461,
   1460, 1462, 1464, 1466, 1463, 1474, 1479, 1465, 1467, 1468, 1470, 1472, 1473, 1475, 1476,
   1477, 1457, 1478, 1480, 1482, 1484, 1486, 587, 1721, 1485]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1402 : check 1013433 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000075ff5ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff77ff5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 873520 0x1fdd75ffffffff7d7ff77df5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7ffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1402 = true := by
  decide +kernel

private theorem stage1402 : Verified 1400 1013433 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000075ff5ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff77ff5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1402 stage1302 step1402
  rwa [show 1300 + batch1402.length = 1400 by decide +kernel] at h

private def batch1502 : List ℕ :=
  [1488, 1491, 1490, 1492, 1494, 1289, 1469, 1495, 1508, 1510, 1496, 1500, 1505, 1497, 1503,
   1498, 1502, 1504, 1506, 1512, 1514, 1501, 1513, 1515, 1520, 1519, 1516, 1509, 1518, 1521,
   1522, 1507, 1529, 1524, 1525, 1530, 1526, 1533, 1528, 1532, 1534, 1536, 977, 1103, 1527,
   1319, 1517, 1558, 1535, 1538, 1539, 1283, 1540, 1542, 1544, 1546, 1537, 1566, 1545, 1548,
   1550, 1551, 1554, 1557, 1552, 1556, 479, 1541, 1560, 1562, 1555, 1565, 1563, 1569, 1547,
   1564, 1572, 1570, 1575, 1568, 1573, 1586, 1577, 1574, 1576, 1578, 1580, 1582, 1584, 1588,
   1561, 1589, 1581, 1587, 1590, 1592, 1594, 1585, 997, 1595]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1502 : check 1164097 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000d7f77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdfffd7ffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1013433 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000075ff5ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff77ff5f75ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdf7fd7ffffdfdff7ff7d7fd7dfffdfff7dffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1502 = true := by
  decide +kernel

private theorem stage1502 : Verified 1500 1164097 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000d7f77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdfffd7ffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1502 stage1402 step1502
  rwa [show 1400 + batch1502.length = 1500 by decide +kernel] at h

private def batch1602 : List ℕ :=
  [1091, 1593, 1596, 1599, 1598, 1600, 1602, 1579, 1605, 1603, 1606, 1608, 1611, 1604, 1610,
   1612, 1614, 1616, 1617, 1487, 1618, 1620, 1615, 1634, 1625, 743, 1621, 1622, 1624, 1623,
   1626, 1628, 1633, 881, 1381, 1629, 1632, 1635, 1630, 1636, 1631, 1638, 1591, 1640, 1639,
   1650, 1661, 1642, 1644, 1645, 1641, 1646, 1648, 1647, 1653, 1652, 1651, 1656, 1643, 1193,
   1655, 1654, 1658, 1659, 1662, 1665, 839, 1649, 1660, 1664, 1666, 1668, 1670, 1672, 1673,
   1680, 1687, 1674, 1675, 1671, 1676, 1678, 1677, 1683, 1682, 1684, 439, 1685, 1686, 827,
   2481, 1688, 1690, 1692, 1694, 1696, 1679, 1752, 1695, 1698]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1602 : check 1323598 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000005d5fdffd77dffffdff7f7dd7ddfff7ff77f7ddf7ff7f7ff7ff7ddf5ff7ff7d77f7dd77ffdff7fffffdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfff7dff7f7fd7ffffdf7ffdfffdfffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff7fffff5dfffffffdfffffdff7ffddffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1164097 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000d7f77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfdf7dff7f7fd7ffffdf7ffdfffd7ffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff5fffff5dfff7ff7dfffffdff7ffddffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1602 = true := by
  decide +kernel

private theorem stage1602 : Verified 1600 1323598 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000005d5fdffd77dffffdff7f7dd7ddfff7ff77f7ddf7ff7f7ff7ff7ddf5ff7ff7d77f7dd77ffdff7fffffdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfff7dff7f7fd7ffffdf7ffdfffdfffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff7fffff5dfffffffdfffffdff7ffddffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1602 stage1502 step1602
  rwa [show 1500 + batch1602.length = 1600 by decide +kernel] at h

private def batch1702 : List ℕ :=
  [1667, 1689, 1700, 1702, 1701, 1704, 1703, 1706, 1705, 1710, 1361, 1708, 1712, 1714, 1715,
   1691, 1707, 1713, 1716, 1717, 1780, 1869, 1718, 1459, 1720, 1719, 1722, 1724, 1613, 1725,
   1726, 1728, 1729, 1731, 1730, 1732, 1734, 1736, 1738, 1737, 1727, 1740, 1742, 1744, 1746,
   907, 1735, 1745, 787, 1739, 1109, 1748, 1743, 1750, 1757, 1754, 1749, 1755, 1756, 1758,
   1760, 1751, 1768, 1761, 1762, 1764, 1766, 1711, 1767, 1765, 1770, 1775, 1571, 1773, 1771,
   1429, 1772, 1774, 1776, 1237, 1779, 1778, 1781, 1033, 709, 1782, 1785, 1784, 1786, 1788,
   1790, 1792, 1791, 1794, 1795, 1796, 1797, 1763, 1798, 941]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1702 : check 1491485 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000007dd77dfdff7df7dfdff7ffdff5dffdffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7f7ff7ff7ddf5ff7fffd77f7df77ffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dff7f7fd7ffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffff7fffff5dfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1323598 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000005d5fdffd77dffffdff7f7dd7ddfff7ff77f7ddf7ff7f7ff7ff7ddf5ff7ff7d77f7dd77ffdff7fffffdf7dffffffff7dfff77ff7ff5ffff7fdffdfdf7ddffdfff7dff7f7fd7ffffdf7ffdfffdfffffdfdff7ff7d7fd7dfffffff7fffffffffddffff7f77fffff7fffff5dfffffffdfffffdff7ffddffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1702 = true := by
  decide +kernel

private theorem stage1702 : Verified 1700 1491485 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000007dd77dfdff7df7dfdff7ffdff5dffdffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7f7ff7ff7ddf5ff7fffd77f7df77ffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dff7f7fd7ffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffff7fffff5dfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1702 stage1602 step1702
  rwa [show 1600 + batch1702.length = 1700 by decide +kernel] at h

private def batch1802 : List ℕ :=
  [1800, 1805, 1802, 1803, 1793, 1804, 1806, 1808, 1171, 1807, 1810, 1812, 1814, 1815, 859,
   883, 1809, 1723, 2649, 1816, 1799, 1813, 1818, 1820, 1822, 1824, 1825, 1769, 1826, 1828,
   1827, 1523, 1830, 1832, 1681, 1845, 1834, 1835, 1840, 1833, 1836, 1838, 1842, 1844, 1821,
   1839, 1846, 1817, 313, 1837, 1841, 1843, 1850, 1855, 1848, 1852, 1851, 1854, 1857, 1819,
   1853, 1856, 1858, 1860, 1862, 1864, 1859, 1870, 1863, 1866, 1868, 1865, 1875, 1872, 1874,
   1876, 1878, 1880, 1881, 1884, 1885, 1423, 1151, 1882, 1886, 1888, 1890, 1892, 1894, 1896,
   1883, 1895, 1887, 1893, 1891, 1952, 1899, 1897, 1904, 1902]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1802 : check 1671255 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000010000000000014bfdff5d77dffd7fff5f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffffffffffddfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1491485 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000007dd77dfdff7df7dfdff7ffdff5dffdffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7f7ff7ff7ddf5ff7fffd77f7df77ffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dff7f7fd7ffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffff7fffff5dfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1802 = true := by
  decide +kernel

private theorem stage1802 : Verified 1800 1671255 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000010000000000014bfdff5d77dffd7fff5f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffffffffffddfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1802 stage1702 step1802
  rwa [show 1700 + batch1802.length = 1800 by decide +kernel] at h

private def batch1902 : List ℕ :=
  [1900, 1903, 1898, 1906, 1908, 1847, 911, 1905, 1911, 1910, 1912, 1914, 1915, 1920, 1925,
   1916, 1918, 1917, 1923, 1922, 1924, 1926, 857, 1999, 1928, 1930, 1929, 1909, 1849, 1919,
   1932, 1934, 1935, 1938, 1940, 1945, 1936, 1942, 1937, 1950, 1955, 1941, 1944, 1947, 1223,
   1927, 1946, 1829, 1921, 1939, 1953, 1948, 1954, 1956, 1958, 1943, 1201, 1960, 1962, 1957,
   1959, 1964, 1966, 1965, 1968, 1963, 1970, 1969, 1976, 1971, 1972, 1974, 1978, 1967, 1981,
   1980, 1982, 1984, 1986, 1988, 1990, 1991, 1989, 1992, 1994, 1977, 1975, 1985, 1961, 1996,
   1983, 1995, 1998, 2000, 2002, 2001, 2004, 2005, 2006, 2007]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1902 : check 1862673 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000f7ddf7f7dfffff5fffd7fffdf7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1671255 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000010000000000014bfdff5d77dffd7fff5f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdf7ddffdfff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7f7ffffffffffffddfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1902 = true := by
  decide +kernel

private theorem stage1902 : Verified 1900 1862673 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000f7ddf7f7dfffff5fffd7fffdf7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1902 stage1802 step1902
  rwa [show 1800 + batch1902.length = 1900 by decide +kernel] at h

private def batch2002 : List ℕ :=
  [2010, 2013, 2008, 2012, 2014, 2015, 1543, 2016, 2018, 2019, 1051, 2009, 2022, 2025, 2020,
   2021, 2028, 2023, 2024, 2026, 2030, 2031, 2034, 2035, 2032, 2036, 2038, 2040, 2042, 2044,
   2046, 2048, 2050, 2047, 2037, 2043, 2049, 2033, 2045, 2052, 2051, 2055, 2054, 2056, 2058,
   2057, 2068, 2061, 2060, 2059, 2064, 2065, 2062, 2066, 2070, 2072, 2067, 2076, 2041, 2074,
   2071, 2079, 2078, 2080, 2082, 2084, 1709, 2086, 2093, 2075, 2085, 2088, 2090, 2092, 2091,
   2094, 2095, 2077, 2144, 2180, 2097, 2096, 2098, 2100, 2102, 2104, 2103, 2106, 2109, 2108,
   2110, 2101, 2105, 2112, 1913, 2107, 2114, 2116, 2115, 2118]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step2002 : check 2067045 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000010000005d7ff7fd75ffdf7fdfff7fd7fdf7f7ddf7f7dfffff5fffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1862673 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000f7ddf7f7dfffff5fffd7fffdf7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdfffffdff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddf7ff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdff7ff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch2002 = true := by
  decide +kernel

private theorem stage2002 : Verified 2000 2067045 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000010000005d7ff7fd75ffdf7fdfff7fd7fdf7f7ddf7f7dfffff5fffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch2002 stage1902 step2002
  rwa [show 1900 + batch2002.length = 2000 by decide +kernel] at h

private def batch2073 : List ℕ :=
  [2120, 2121, 2122, 2124, 2126, 2123, 2134, 2125, 2127, 2130, 2133, 2128, 2119, 2132, 2139,
   2136, 2135, 1277, 2138, 2117, 2142, 2145, 2140, 2146, 2148, 2150, 2152, 2154, 2149, 1987,
   2156, 2151, 2157, 2158, 2160, 2162, 2163, 2166, 2169, 2164, 2089, 1031, 2147, 2172, 2175,
   389, 2334, 2723, 2155, 2165, 2168, 2170, 2159, 2176, 1409, 2174, 2178, 2177, 2183, 2181,
   2167, 2171, 2184, 2185, 1259, 2173, 2182, 2186, 1951, 2189, 449]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step2073 : check 2213121 0x800000000000000000200000000000000000000000000000000000000000200000000000000000000000000000000000040000000000000000000000000000000000027f7fffdfdff5df5fffd7ff7ff75ffdf7fdfff7fd7fdf7f7ddfff7dfffffdfffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7ffffff7fffffdf7fffffffff7dfff77ff7ff7ffffffdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7fffd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2067045 0x20000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000010000000010000005d7ff7fd75ffdf7fdfff7fd7fdf7f7ddf7f7dfffff5fffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7fffdff7fffffdf7fffffffff7dfff77ff7ff5ffff7fdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7f7fd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch2073 = true := by
  decide +kernel

private theorem stage2073 : Verified 2071 2213121 0x800000000000000000200000000000000000000000000000000000000000200000000000000000000000000000000000040000000000000000000000000000000000027f7fffdfdff5df5fffd7ff7ff75ffdf7fdfff7fd7fdf7f7ddfff7dfffffdfffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7ffffff7fffffdf7fffffffff7dfff77ff7ff7ffffffdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7fffd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch2073 stage2002 step2073
  rwa [show 2000 + batch2073.length = 2071 by decide +kernel] at h

private def earlyMask : ℕ := 0x800000000000000000000000000000000000000000000000000000400000ff7ff5df7f7df7fdf5f7dfffdffff5ffff77f7ff7ff7dffdf77fffdfffffffdff7df7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff
private def lateMask : ℕ := 0x800000000000000000200000000000000000000000000000000000000000200000000000000000000000000000000000040000000000000000000000000000000000027f7fffdfdff5df5fffd7ff7ff75ffdf7fdfff7fd7fdf7f7ddfff7dfffffdfffd7fffff7dffdff5d77dfffffff7f7ff7fdffd77dffff7df7dfdffffffff5dfffffdf7dffffdff7f7fd7ddfff7fff7f7ddffff7ffff7ff7ddf5ff7fffd77f7df7ffffff7fffffdf7fffffffff7dfff77ff7ff7ffffffdffffdffddffffff7dffff7fdfffffdf7ffffffdfffffdfdfffff7fffd7dfffffff7ffffffffffdffff7fffffffffffffffdfffffffdfffffdfffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def ppMask : ℕ := 0x20008a20028028a00a00200800220220808822808020200808220028208a00820a20828208020a08200820020a00208808808008a20208828028020220208820828228820800228800220a20a082080a8228800800a28028228820a00a08a20228a2020a828828228a20aa8a2aa8
private def predTable : ℕ := 0x35f00000000000000000000000000000000000000035b00000000035900035500000000034900000000000000000000000000000000034700033d00000000000000000000000000033b00033700000000033500032b00000000000000000000000000032900031d0000000000000000000000000000000003130000000000000000000000000003050000000000000000000000000000000000000003010000000002f90000000000000000000002f50000000002ef0000000000000002e70000000000000000000002e30000000002dd0000000000000002d90000000002d70002cf0000000000000000000002c50000000000000000000000000002bd0000000000000000000002b30000000000000000000000000002ab0000000000000000000002a50000000000000002a100000000029500000000000000000000000000000000029300028d00000000000000028700000000000000028300000000028100027700000000000000000000000000027100000000000000026b00000000000000026900026500000000025f00000000000000025900000000000000025700025100000000000000024b00000000000000024100000000000000000000000000023b00000000000000023900023300000000000000022d00000000000000022300000000000000000000000000021d00000000000000021100000000000000000000000000000000020b0000000000000002090001fd0000000000000000000000000000000001f70000000000000001f30000000001eb0000000000000000000001e70000000001df0000000000000000000001d30000000000000000000000000000000001cf0000000001cd0001c90000000001c10000000000000000000001bb0000000000000001b70000000001b10000000000000001af0001a50000000000000000000000000001a300019900000000000000000000000000019100000000000000000000018d00000000018500000000000000000000017f00000000000000017b00000000017500000000000000016f00000000000000016900000000000000016700016100000000000000015d00000000015b00015700000000015100000000000000014b00000000000000013d00000000000000000000000000000000000000013900000000013700013300000000012500000000000000000000000000000000000000012100000000011b00000000000000011900011500000000010f00000000000000010d0001070000000000000001010000000000000000fb0000000000000000f30000000000000000000000f10000ef0000e90000000000000000e50000000000e30000df0000000000d30000000000000000000000000000000000c70000000000000000000000000000000000c50000c10000000000bf0000b50000000000000000000000000000b30000ad0000000000000000a90000000000a70000a300000000009d00000000000000009700000000000000009500008b00000000000000000000000000008900008300000000000000007f00000000007d00007900000000007100000000000000000000006d00000000006b00006700000000006500006100000000005900000000000000000000005300000000000000005100004f00004900000000000000004700004300000000003d00000000000000003b00003500000000000000003100000000002f00002b00000000002900002500000000001f00000000000000001d00001b00001900001700001300000000001100000d00000000000b000009000007000005000003000000000000000
private def predOf (m : ℕ) : ℕ := Nat.mod (Nat.shiftRight predTable (Nat.mul 12 m)) 4096

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ppMask_ok : ∀ m ∈ List.range 880, m % 2 = 1 →
    (ppMask.testBit m = true ↔ m.primeFactors.card = 1) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pred_ok : ∀ m ∈ List.range 880, earlyMask.testBit m = true →
    m % 2 = 1 → ppMask.testBit m = true → 3 < m →
    predOf m < m ∧ predOf m % 2 = 1 ∧ ppMask.testBit (predOf m) = true ∧
      lateMask.testBit (predOf m) = true ∧
      ∀ d ∈ List.range (m - predOf m), 0 < d → (predOf m + d) % 2 = 1 →
        ppMask.testBit (predOf m + d) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem early_lt : earlyMask < 2 ^ 880 := by decide +kernel

private theorem reach (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 602) : a n ∈ terms 600 := by
  obtain _ | i := n
  · omega
  have h : i < (terms 600).length := by rw [lengthTerms]; omega
  rw [readAt h, List.getD_eq_getElem _ _ (by rwa [List.length_reverse])]
  exact List.mem_reverse.mp (List.getElem_mem _)

private theorem index_lt {i b n : ℕ} (size : b < 2^n) (bit : b.testBit i = true) : i < n := by
  by_contra! high
  have h : b < 2^i := lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) high)
  rw [Nat.testBit_eq_false_of_lt h] at bit
  contradiction

private theorem pp_iff {m : ℕ} (hm : m < 880) (odd : m % 2 = 1) :
    ppMask.testBit m = true ↔ IsPrimePow m := by
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  exact ppMask_ok m (List.mem_range.mpr hm) odd

private theorem key {m u : ℕ} (bit : earlyMask.testBit m = true) (odd : Odd m)
    (pp : IsPrimePow m) (hu : IsGreatest {x : ℕ | Odd x ∧ IsPrimePow x ∧ x < m} u) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = u := by
  obtain ⟨⟨uo, up, ult⟩, hub⟩ := hu
  have lt : m < 880 := index_lt early_lt bit
  have mo := Nat.odd_iff.mp odd
  have uo' := Nat.odd_iff.mp uo
  have u3 : 3 ≤ u := by have := up.one_lt; omega
  obtain ⟨hlt, ho, hb, hl, hgap⟩ :=
    pred_ok m (List.mem_range.mpr lt) bit mo ((pp_iff lt mo).mpr pp) (by omega)
  have h1 : predOf m ≤ u := hub ⟨Nat.odd_iff.mpr ho, (pp_iff (by omega) ho).mp hb, hlt⟩
  have h2 : u = predOf m := by
    by_contra hne
    have hg := hgap (u - predOf m) (List.mem_range.mpr (by omega)) (by omega)
    rw [show predOf m + (u - predOf m) = u by omega, (pp_iff (by omega) uo').mpr up] at hg
    exact absurd (hg uo') (by decide)
  subst h2
  exact occurs (present stage2073 (by omega) hl)

private theorem target : OMA.R_oeis_a357735_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi odd pp u hu
  exact key (below stage602 (reach n (by omega) hi)) odd pp hu

end A357735Range602

theorem OMA.solution : OMA.R_oeis_a357735_R1_H2_R1_H1_R1_H2_R1.H1 := A357735Range602.target
