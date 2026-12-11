[English](README.md) | **한국어**

# 논문 초고 (영어) + 한국어 요약

**판 2 (2026-12-12): `axay_asymptotic_v2.tex` / `axay_asymptotic_v2.pdf`(33쪽), `axay_asymptotic_summary_ko_v2.tex` / `.pdf`(5쪽).** 제목은 *… the exact constant for every a, with a formal proof*입니다. 새 13절이 추측을 모든 a ≥ 1에서 증명합니다: |M_a(n) − n²/(a³D(a))| ≤ 7(n+1) (정리 13.1, Lean `Asym.Mmin_asymptotic_ge1`). a = 1의 짧은 증명(1차 조건의 부호 동역학, 11c ≤ 1), a = 2, 3, 4(Lean이 확인한 인증서), 5 ≤ a ≤ 63의 해석적 증명 개요(`../gap_a5_127/proof_a5_127_v2.md`)가 들어 있습니다. 초록, 서론, Lean 절, 맺음말도 그에 맞게 고쳤습니다. 아래의 판 1은 그대로 둡니다.

`axay_asymptotic.tex` / `axay_asymptotic.pdf` — *Monochromatic solutions of ax + ay = z: the exact constant for large a, with a formal proof* (초고, 2026-12-11, 31쪽, 영어).

**한국어 요약(4쪽):** `axay_asymptotic_summary_ko.pdf` (원본 `axay_asymptotic_summary_ko.tex`). 결과, 증명의 흐름, Lean 대응을 담았고, 정리 번호는 영어 원본과 같습니다. 증명 전문의 한국어판은 `../asymptotic/PROOF_ASYMPTOTIC.md`와 `../asymptotic/SECOND_ORDER.md`입니다.

**내용.**
- 주정리: 정수 a ≥ 65536과 모든 n에 대해 (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶).
- 정리 1.3 (다음 두 항): 정수 a ≥ 64와 모든 n에 대해 M_a(n) ≥ (1 − 1/(2a) + 1/(2a²) − 2/a³)·n²/(8a⁶) − 4n.
- 정리 1.5 (정확한 상수): 정수 a ≥ 64와 모든 n에 대해 n²/(a³D(a)) − 4n ≤ M_a(n) ≤ n²/(a³D(a)) + 7n이고(D(a) = 8a³ + 4a² − 2a + 1, 상한은 모든 a ≥ 2), 모든 실수 a ≥ 64에서 연속 문제의 최솟값은 정확히 J_min(a) = a/D(a)입니다. 그래서 a ≥ 64에서 추측 M_a(n) = n²/(a³D(a)) + O(n)이 증명됩니다.
- 증명 전체(양방향 이산 ↔ 연속 환원(보조정리 2.3), 안정성 보조정리, 충전 보조정리 C·H·R, 사다리, 경우 나누기).
- Lean 형식화 설명과 대응표(`mono-axay-z-asymptotic-lean4`).
- 9절: 배수가 아닌 수가 문턱으로 칠해진 부류에서 둘째 항 −1/(2a)를 증명합니다.
  - 명제 9.1: 배수의 첫 경계만 옮긴 간단한 색칠이 8a²J ≤ 1 − 1/(2a+5)를 줍니다. 그래서 전체 최솟값도 8a²J_min ≤ 1 − 1/(2a+5)입니다.
  - 명제 9.2: 문턱 부류에서는 8a²J ≥ 1 − 1/(2a) − 1.001/a²입니다(a ≥ 8192).
  - 두 명제와 극한 a(1 − 8a²J_min,문턱) → 1/2를 모두 Lean으로 검증했습니다. g*의 값 J(g*) = a/D는 명제 12.2입니다.
  - 자세한 한국어 판은 `../asymptotic/SECOND_ORDER.md`입니다.
- 10절: 모든 색칠의 둘째 항.
  - 정리 10.1: 모든 실수 a ≥ 32768(따름정리 12.16으로 a ≥ 64)과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) − 1/a³입니다. 그래서 1 − 1/(2a) − 1/a³ ≤ 8a²J_min ≤ 1 − 1/(2a+5)이고 a(1 − 8a²J_min) → 1/2입니다.
  - 문턱을 균형점 γ(Q(2γ) = γ)에서 잽니다. 거기서는 반쪽 정사각형 하한이 항등식(보조정리 10.4)이 되어, 모든 결함에 γ까지 거리의 두 배를 정확히 매깁니다. 명제 10.5와 먼 빨강 보조정리 10.6으로 증명을 마칩니다.
  - Lean으로 검증했습니다(`Asym.J_second_order`, `Asym.Mmin_lower_second`). 한국어 판은 `../asymptotic/SECOND_ORDER.md` §6입니다.
- 11절: 셋째 항.
  - 정리 11.1: 모든 실수 a ≥ 32768(따름정리 12.16으로 a ≥ 64)과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³입니다. 정리 1.3은 이것의 이산판입니다.
  - 명제 11.2: 두 문턱을 가진 색칠(배수는 [0, A), 배수가 아닌 수는 [0, B)에서 빨강)이 8a²J = 4a²/(4a² + 2a − 1)을 줍니다. 그래서 a²(8a²J_min − 1 + 1/(2a)) → 1/2입니다(따름정리 11.3).
  - 셋째 항은 균형점 아래의 파랑 배수가 균형점 위로 밀어낸 빨강의 비용입니다(보조정리 11.4, 11.5).
  - Lean으로 검증했습니다(`Asym.J_third_order`, `Asym.Jmin_third_bounds`, `Asym.Jmin_third_order`, `Asym.Mmin_lower_third`). 한국어 판은 `../asymptotic/SECOND_ORDER.md` §7입니다.
- 12절: 정확한 값.
  - 정리 12.1: 모든 실수 a ≥ 64와 모든 색칠에서 J ≥ a/D(a)입니다. 명제 12.2: g*(배수는 [0, 4a³/D)와 꼬리 [a(1 − 1/D), a]에서, 배수가 아닌 수는 [0, (4a³ + 2a²)/D)에서 빨강)는 J = a/D입니다. 그래서 J_min(a) = a/D(a)입니다(따름정리 12.3 = 정리 1.5). 이산 상한 n²/(a³D) + 7n(따름정리 12.3의 증명)은 g*의 이산판을 씁니다. n = a²D(a)t이면 문턱이 블록 끝에 놓여 계단 밀도가 가산 집합을 빼고 g*와 같으므로, 보조정리 2.3의 둘째 부등식을 쓸 수 있습니다.
  - 11절을 세 곳 다듬습니다. 균형점 위의 빨강은 밀도가 1 − 1/a 이하이고(보조정리 12.5), 빨강 배수는 빨강 합의 항 W₀가 갚으며(보조정리 12.4), 빨강 꼬리의 바깥 빨강 쌍은 삼각형 Fubini로 정확히 셉니다(보조정리 12.7). 그러면 하한의 최솟값이 g*의 균형점에서 정확히 a/D이고(보조정리 12.9), 나머지 경우는 8a²J ≥ 1입니다.
  - 32768에서 128로(12절 끝): 창의 크기가 상수인 보조정리 R(보조정리 12.11), 가정 2e ≤ b로 약하게 한 보조정리 H(12.12), a ≥ 108에서 쓰는 먼 빨강 보조정리(12.13), 반쪽 빨강 결손이 클 때 쓰는 명제 11.6의 거친 꼴(12.14)로 1–4단계를 a ≥ 128에서 다시 합니다(명제 12.15). 따름정리 12.16은 정리 10.1, 11.1, 1.3을 a ≥ 64로 넓힙니다.
  - 128에서 64로(12절 끝): 문턱 아래의 파랑과 위의 빨강을 따로 두는 보조정리 H(12.17), 균형점에서 β(γ) = Red_r([γ, 2γ])라서 β(γ) ≤ (γ + 2)/a라는 항등식(12.18), a ≥ 64의 먼 빨강 보조정리(12.19), 흡수 항을 남긴 γ ≥ 1/3의 명제 11.6 거친 꼴(12.20)로 1–4단계를 a ≥ 64에서 다시 합니다(명제 12.21).
  - Lean으로 검증했습니다(`Asym.J_exact_64`, `Asym.Jmin_exact_64`, `Asym.Mmin_lower_exact_64`, `Asym.J_star_opt`, 이산 상한 `Asym.Mmin_upper_exact`, 양쪽 경계 `Asym.Mmin_exact_64`; a ≥ 32768, a ≥ 128인 이전 판은 `Asym.J_exact`, `Asym.J_exact_128`). 한국어 판은 `../asymptotic/SECOND_ORDER.md` §8입니다(문턱 128과 64는 §8.8–8.9).
- a = 2, 3, 4의 동반 결과는 배경으로만 언급합니다. 5 ≤ a ≤ 63의 하한은 열려 있습니다(맺음말). 상한은 모든 a ≥ 2에서 성립합니다.

**빌드.**

    pdflatex axay_asymptotic.tex
    pdflatex axay_asymptotic.tex
    xelatex axay_asymptotic_summary_ko.tex     # 한국어 요약
    xelatex axay_asymptotic_summary_ko.tex

영어 논문은 표준 TeX Live 패키지만 씁니다(amsart, hyperref, xurl, booktabs, enumitem, alltt, needspace, longtable). 한국어 요약은 XeLaTeX의 `fontspec`과 Noto Serif CJK KR, Noto Sans CJK KR, Noto Sans Mono CJK KR 글꼴이 필요합니다.

**내기 전에 정할 것.**
- 저자 이름과 소속: 지금은 `\author{RO-BURa}`입니다(파일 안의 `TODO` 주석).
- 감사의 글: AI 어시스턴트를 썼다는 문장을 넣어 두었습니다. arXiv 등은 AI 사용을 밝히도록 권합니다. 문구는 바꿔도 됩니다.
- 참고문헌: 서지 정보를 한 번 더 확인하세요. Costello–Elvin(J. Comb. 2023)과 De Loera 외(arXiv:2410.21651)는 원문에서 확인했고, 나머지는 표준 서지입니다.
