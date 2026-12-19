#include <stdint.h>

/* Standalone register-level application: main.c configures the clocks/FPU.
 * ST's startup assembly copies .data and clears .bss before calling main.
 */
void SystemInit(void)
{
    *(volatile uint32_t *)0xE000ED08UL = 0x08000000UL;
}

/* No C++ constructors or C library initialization are used by this image. */
void __libc_init_array(void)
{
}
